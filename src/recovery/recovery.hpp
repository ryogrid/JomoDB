#pragma once

// Recovery (05-wal-and-recovery.md section 5), run inside
// Db::open before the Db is returned. The WAL is the only
// authority on what committed; the DB file may hold any
// steal/no-force mix of committed, uncommitted, and partially
// undone state.
//
// Phase 1 (analysis) is a pure scan of the WAL file and runs
// before DbInner exists; phases 2–3 (redo, undo) replay logical
// after-/before-images through the tree inside DbInner and write
// no WAL records, so a crash during recovery is harmless: the
// next open runs the same three phases over the same WAL.

#include <cstdint>
#include <unordered_map>
#include <unordered_set>

#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "wal/log_record.hpp"

namespace jomodb {

struct DbInner;

struct WalAnalysis {
    // Offset just past the last valid record. Scanning stops at
    // the first incomplete or CRC-failing record — the torn tail;
    // everything from there on is ignored, and new appends start
    // at valid_log_end, overwriting it.
    std::uint64_t valid_log_end = 0;
    // LSN of the last valid Checkpoint record in the prefix, or
    // 0 when there is none. Normal recovery starts its replay
    // here (D18): a Checkpoint is appended only by shutdown,
    // after every active transaction was aborted and the DB
    // file was synced through the record's own LSN, so no
    // transaction spans one and every pre-checkpoint effect is
    // already durable in the DB file. The D8(b) rebuild ignores
    // this and always replays from offset 0.
    std::uint64_t last_checkpoint_lsn = 0;
    std::uint64_t max_tx_id = 0;
    // Transactions with a Commit record.
    std::unordered_set<TxId> committed;
    // Losers: transactions with at least one Update record and no
    // Commit record (crashed mid-flight, or aborted at runtime).
    std::unordered_set<TxId> losers;
};

// Phase 1: one forward scan of the WAL from offset 0, verifying
// each record's CRC. `wal_size` is the file's current size.
std::expected<WalAnalysis, ErrorState> analyze_wal(const File& wal, std::uint64_t wal_size);

// Phases 2–3 against a constructed DbInner whose log manager
// starts at analysis.valid_log_end: redo replays committed
// transactions' after-images in log order, starting at
// analysis.last_checkpoint_lsn (offset 0 when the log holds no
// Checkpoint record), which establishes the final value of
// every key any committed transaction wrote at or after that
// point — keys written only before it already hold their final
// value in the synced DB file; undo then restores, for each key
// written only by losers, the before-image of the first update
// to that key at or after the same point. (Undo is per key,
// not per transaction: a runtime-aborted loser's before-image is
// stale for any key a later transaction committed, so walking
// prev-LSN chains after redo would clobber committed values —
// see 05 section 5's order note.)
// A page checksum failure during replay is Error::Corrupt; the
// open path treats that as a torn DB page and falls back to the
// D8(b) rebuild (05 section 7) instead of failing the open.
std::expected<void, ErrorState> run_recovery(DbInner& inner, const WalAnalysis& analysis);

// Phase 2 alone (redo), against a DbInner over a FRESH DB file:
// the D8(b) torn-page rebuild (05 section 7). Only committed
// transactions' after-images are applied, in log order; losers
// are never applied to the fresh tree, so no undo phase exists
// here — the rebuilt file's logical content is exactly the
// committed state of the analyzed prefix.
std::expected<void, ErrorState> replay_committed(DbInner& inner,
                              const WalAnalysis& analysis);

}  // namespace jomodb
