// ARIES recovery (design-mvcc/04-aries-recovery.md): analysis,
// redo, undo, and the both-meta-invalid ladder's EndCheckpoint
// search. The phase overview is in recovery.hpp; this file is
// the mechanism.
//
// Two interpretation notes, where the design leaves the concrete
// mechanism to the implementation:
//
//   * Undo is LOGICAL (key-level), not record inversion, and it
//     does not walk 04 section 6.3's version chains (Phase 2
//     machinery that does not exist yet). Inverting individual
//     records in place, ARIES-textbook style, is not sound for
//     this log: B-tree leaf inserts shift bytes, so a winner's
//     spans — recorded against a page state that still contained
//     the loser's cell — neither invert cleanly once the loser's
//     cell is gone nor re-apply cleanly onto a state without it,
//     and a loser's spans cannot be removed from the middle of a
//     page's history for the same reason. Instead, recovery
//     first RECONSTRUCTS each loser record's key-level effect:
//     a disk page always holds a prefix state of its page's
//     record sequence (records for a page are appended under
//     its write latch, in order, and the page stamp names the
//     last one reflected), so the pre-redo disk image and every
//     PageImage record are true historical states of the page —
//     anchors. Replaying a loser page's records from its oldest
//     anchor, parsing the leaf cells before and after each loser
//     Update, yields exactly the (key, before-image) pairs the
//     runtime rollback keeps in its write set. Undo then applies
//     those pairs through the tree in the chain walk's order,
//     and the CLRs it appends are the real diffs of those tree
//     operations — the same form the runtime rollback writes
//     (core/tx.cpp), so redo and any later undo treat them
//     uniformly. Structural records (splits, separators) are
//     never logically undone: they are nested top actions (03
//     section 2.6) and stay, exactly as a runtime rollback
//     leaves them. One residual remains, in a narrow bound:
//     the reconstruction's record lists reach back to the
//     oldest loser's first record, and a usable disk image
//     anchors any page it covers — so the only uncompensated
//     case is a page with NO usable disk image (torn) whose
//     epoch-opening PageImage is itself no longer in the
//     retained log (truncated away, the epoch having been
//     opened by another transaction before the loser's first
//     record): a loser record older than the earliest
//     surviving anchor on such a page has its key effect
//     already baked into the anchor and is chain-walked
//     without compensation. The Phase 2 version chains retire
//     this residual.
//
//   * Span application is a splice: a record's spans replace,
//     in ascending offset order, each span's before-range in the
//     page image with its after-range. The live writer only
//     produces equal-length spans, for which the splice is a
//     plain overwrite; the general form also covers the
//     length-changing spans the codec admits (and the fuzz
//     suite generates).

#include "recovery/recovery.hpp"

#include <algorithm>
#include <cstring>
#include <map>
#include <optional>
#include <queue>
#include <set>
#include <utility>
#include <vector>

#include "core/db_inner.hpp"
#include "storage/page.hpp"
#include "tree/page_change_sink.hpp"
#include "tree/page_diff.hpp"
#include "tree/tree.hpp"

namespace jomodb {
namespace {

template <typename T, typename U>
std::expected<T, ErrorState> fail_like(const std::expected<U, ErrorState>& r) {
    return std::unexpected(r.error());
}

bool is_page_bearing(LogRecordType type) {
    return type == LogRecordType::kUpdate || type == LogRecordType::kCLR ||
           type == LogRecordType::kPageImage ||
           type == LogRecordType::kPageRewrite;
}

// Whether a page-bearing record actually changes page bytes for
// DPT purposes: a CLR with no spans (the dummy and fallback
// CLRs, page_id 0) touches no page; every other page-bearing
// record does.
bool touches_page(const LogRecord& record) {
    if (record.type == LogRecordType::kCLR && record.spans.empty()) {
        return false;
    }
    return is_page_bearing(record.type);
}

// ------------------------------------------------------------------
// Analysis helpers
// ------------------------------------------------------------------

// Resets the ATT/DPT of `analysis` to an EndCheckpoint's
// snapshots (04 section 2, step 2). The snapshot's ATT entries
// carry no undoNextLSN (the codec has no field for it), so an
// Aborting entry's is resolved from the record at its last LSN:
// a CLR dictates its own undoNextLSN, an Abort record the record
// before it, anything else the record itself.
std::expected<void, ErrorState> adopt_snapshot(const LogReader& reader,
                                               const LogRecord& ckpt,
                                               LogAnalysis& analysis) {
    analysis.att.clear();
    analysis.dpt.clear();
    for (const AttEntry& entry : ckpt.att) {
        TxAttState state;
        state.status = entry.status;
        state.first_lsn = entry.first_lsn;
        state.last_lsn = entry.last_lsn;
        switch (entry.status) {
            case AttStatus::kRunning:
                state.undo_next_lsn = entry.last_lsn;
                break;
            case AttStatus::kCommitting:
                state.undo_next_lsn = 0;
                break;
            case AttStatus::kAborting: {
                auto last = read_record_at(reader, entry.last_lsn);
                if (!last) return fail_like<void>(last);
                if (last.value().type == LogRecordType::kCLR) {
                    state.undo_next_lsn = last.value().undo_next_lsn;
                } else if (last.value().type == LogRecordType::kAbort) {
                    state.undo_next_lsn = last.value().prev_lsn;
                } else {
                    state.undo_next_lsn = entry.last_lsn;
                }
                break;
            }
        }
        analysis.att[entry.tx_id] = state;
        analysis.max_tx_id = std::max(analysis.max_tx_id, entry.tx_id);
    }
    for (const DptEntry& entry : ckpt.dpt) {
        analysis.dpt[entry.page_id] = entry.rec_lsn;
    }
    return {};
}

// Applies one scanned record to the ATT/DPT under construction
// (04 section 3's per-type rules). EndCheckpoint records are the
// caller's business (adoption resets the tables) and never
// reach this function.
void apply_analysis_record(LogAnalysis& analysis, Lsn lsn,
                           const LogRecord& record) {
    if (record.tx_id != 0) {
        analysis.max_tx_id = std::max(analysis.max_tx_id, record.tx_id);
    }
    if (touches_page(record)) {
        // DPT: the first record for a page since the scan's
        // starting checkpoint sets its recLSN; later ones leave
        // it alone.
        if (!analysis.dpt.contains(record.page_id)) {
            analysis.dpt[record.page_id] = lsn;
        }
    }
    if (record.tx_id == 0) return;  // system record: no ATT entry
    switch (record.type) {
        case LogRecordType::kUpdate:
        case LogRecordType::kPageImage:
        case LogRecordType::kPageRewrite: {
            TxAttState& state = analysis.att[record.tx_id];
            if (state.first_lsn == 0) state.first_lsn = lsn;
            state.last_lsn = lsn;
            if (state.status == AttStatus::kRunning) {
                state.undo_next_lsn = lsn;
            }
            break;
        }
        case LogRecordType::kCLR: {
            TxAttState& state = analysis.att[record.tx_id];
            if (state.first_lsn == 0) state.first_lsn = lsn;
            state.last_lsn = lsn;
            state.status = AttStatus::kAborting;
            state.undo_next_lsn = record.undo_next_lsn;
            break;
        }
        case LogRecordType::kCommit: {
            TxAttState& state = analysis.att[record.tx_id];
            if (state.first_lsn == 0) state.first_lsn = lsn;
            state.last_lsn = lsn;
            state.status = AttStatus::kCommitting;
            break;
        }
        case LogRecordType::kAbort: {
            TxAttState& state = analysis.att[record.tx_id];
            if (state.first_lsn == 0) state.first_lsn = lsn;
            state.last_lsn = lsn;
            state.status = AttStatus::kAborting;
            state.undo_next_lsn = record.prev_lsn;
            break;
        }
        case LogRecordType::kEnd:
            analysis.att.erase(record.tx_id);
            break;
        case LogRecordType::kBeginCheckpoint:
        case LogRecordType::kEndCheckpoint:
        case LogRecordType::kFsmSnapshot:
            break;
    }
}

// ------------------------------------------------------------------
// Page application (redo, roll-forward, rewind)
// ------------------------------------------------------------------

// Splices `record`'s spans into `image`: forward (redo) replaces
// each span's before-range with its after-range; backward (undo)
// the reverse. Span offsets always address the image the splice
// starts from. A result that is not exactly one page, or spans
// that overlap or run past the page, is Corrupt.
std::expected<PageImage, ErrorState> splice_spans(const PageImage& image,
                                                  const LogRecord& record,
                                                  bool forward) {
    std::vector<std::byte> out;
    out.reserve(kPageSize);
    std::size_t cursor = 0;
    for (const LogSpan& span : record.spans) {
        const std::vector<std::byte>& from =
            forward ? span.before : span.after;
        const std::vector<std::byte>& to = forward ? span.after : span.before;
        if (span.offset < cursor || span.offset + from.size() > kPageSize) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        out.insert(out.end(), image.begin() + cursor,
                   image.begin() + span.offset);
        out.insert(out.end(), to.begin(), to.end());
        cursor = span.offset + from.size();
    }
    out.insert(out.end(), image.begin() + cursor, image.end());
    if (out.size() != kPageSize) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    PageImage result;
    std::copy(out.begin(), out.end(), result.begin());
    return result;
}

// Fetches a page for redo/undo work. A checksum failure means
// the on-disk page is torn and no PageImage has repaired it —
// the one unrecoverable page case of 03 section 3.2, reported
// as Corrupt. (A PageImage installation is the only path that
// bypasses the checksum, via BufferPool::load_image.)
std::expected<PageGuard, ErrorState> fetch_for_recovery(DbInner& inner,
                                                        PageId page_id) {
    auto guard = inner.pool.fetch(page_id, LatchMode::kWrite);
    if (!guard) return guard;
    return guard;
}

// Installs a PageImage / PageRewrite record's image on its page
// (03 section 3.2): if the page's current stamp is already at or
// past the record, the disk image is at least as new and nothing
// happens; a torn or missing page is filled from the record via
// load_image. The installed page is stamped with the record's
// LSN.
std::expected<void, ErrorState> install_page_image(DbInner& inner, Lsn lsn,
                                                   const LogRecord& record) {
    std::optional<PageGuard> guard;
    auto fetched = inner.pool.fetch(record.page_id, LatchMode::kWrite);
    if (fetched) {
        guard = std::move(fetched.value());
    } else {
        auto loaded = inner.pool.load_image(record.page_id, record.page_image);
        if (!loaded) return fail_like<void>(loaded);
        guard = std::move(loaded.value());
    }
    if (TreePage::page_lsn_of(guard->bytes()) >= lsn) return {};
    const auto bytes = guard->bytes();
    std::copy(record.page_image.begin(), record.page_image.end(),
              const_cast<std::byte*>(bytes.data()));
    TreePage(guard->bytes()).set_page_lsn(lsn);
    guard->mark_dirty();
    inner.pool.note_page_record(record.page_id, lsn);
    return {};
}

// Applies one Update/CLR record to its page in the forward
// direction, gated by the pageLSN test (04 section 5): a page
// already stamped at or past the record needs nothing.
std::expected<void, ErrorState> apply_forward(DbInner& inner, Lsn lsn,
                                              const LogRecord& record) {
    if (record.type == LogRecordType::kPageImage ||
        record.type == LogRecordType::kPageRewrite) {
        return install_page_image(inner, lsn, record);
    }
    auto guard = fetch_for_recovery(inner, record.page_id);
    if (!guard) return fail_like<void>(guard);
    TreePage page(guard.value().bytes());
    if (page.page_lsn() >= lsn) return {};
    PageImage current;
    const auto bytes = guard.value().bytes();
    std::copy(bytes.begin(), bytes.end(), current.begin());
    auto spliced = splice_spans(current, record, /*forward=*/true);
    if (!spliced) return fail_like<void>(spliced);
    std::copy(spliced.value().begin(), spliced.value().end(),
              const_cast<std::byte*>(bytes.data()));
    TreePage(guard.value().bytes()).set_page_lsn(lsn);
    guard.value().mark_dirty();
    inner.pool.note_page_record(record.page_id, lsn);
    return {};
}

// Appends one record for a transaction during recovery undo,
// chaining prev_lsn through `last_lsn` (in/out).
std::expected<Lsn, ErrorState> append_undo_record(DbInner& inner, TxId tx,
                                                  Lsn& last_lsn,
                                                  LogRecord& record) {
    record.tx_id = tx;
    record.prev_lsn = last_lsn;
    auto appended = inner.append_log_record(record);
    if (appended) last_lsn = appended.value();
    return appended;
}

// ------------------------------------------------------------------
// Undo machinery: reconstructed write sets + the CLR sink
// ------------------------------------------------------------------

// One key-level change of one loser record, reconstructed by
// the anchor replay: `before` is the value the key held just
// before the record (nullopt = the key was absent), which is
// exactly what undo must restore.
struct KeyChange {
    std::string key;
    std::optional<std::vector<std::byte>> before;
};

// The leaf cells of a page image as a key -> value map. Only
// called on images the replay has established as leaves.
std::map<std::string, std::vector<std::byte>> leaf_cells_of(
    const PageImage& image) {
    std::map<std::string, std::vector<std::byte>> cells;
    PageImage copy = image;  // TreePage views a mutable span
    const TreePage page(copy);
    for (std::size_t slot = 0; slot < page.cell_count(); ++slot) {
        const auto cell = page.leaf_cell(slot);
        std::string key(reinterpret_cast<const char*>(cell.key.data()),
                        cell.key.size());
        cells[std::move(key)] = std::vector<std::byte>(cell.value.begin(),
                                                       cell.value.end());
    }
    return cells;
}

// The PageChangeSink recovery undo hands to the tree: the CLR
// form of core/tx.cpp's CaptureSink, minus the write-set
// bookkeeping (the chain walk drives it one record at a time).
// The data page's modification becomes a CLR whose undoNextLSN
// is the record being undone's prevLSN; structural changes the
// undo itself triggers (a split, a merge-free shrink) are
// transaction-0 records — redo-only system changes per 03
// section 2.6 — and set `split_happened`, for which the caller
// appends the dummy CLR that closes the nested top action.
class RecoveryUndoSink final : public PageChangeSink {
  public:
    RecoveryUndoSink(DbInner& inner, TxId tx, Lsn& last_lsn,
                     Lsn undo_target)
        : inner_(inner), tx_(tx), last_lsn_(last_lsn),
          undo_target_(undo_target) {}

    bool wrote_clr = false;
    bool split_happened = false;

    std::expected<void, ErrorState> data_page_changed(
        PageGuard& guard, const PageImage& before) override {
        return write_change(guard, before, /*is_data=*/true);
    }

    std::expected<void, ErrorState> structural_page_changed(
        PageGuard& guard, const PageImage& before) override {
        split_happened = true;
        return write_change(guard, before, /*is_data=*/false);
    }

    std::expected<void, ErrorState> page_created(PageGuard& guard) override {
        LogRecord image;
        image.type = LogRecordType::kPageImage;
        image.page_id = guard.page_id();
        const auto bytes = guard.bytes();
        std::copy(bytes.begin(), bytes.end(), image.page_image.begin());
        auto appended = inner_.append_log_record(image);  // tx 0
        if (!appended) return fail_like<void>(appended);
        inner_.pool.note_page_record(guard.page_id(), appended.value());
        guard.mark_dirty();
        return {};
    }

  private:
    std::expected<void, ErrorState> write_change(PageGuard& guard,
                                                 const PageImage& before,
                                                 bool is_data) {
        PageImage after;
        const auto bytes = guard.bytes();
        std::copy(bytes.begin(), bytes.end(), after.begin());
        // FPI (03 section 3.1): same rule as the runtime path —
        // a chained PageImage (pre-image) before the first
        // change to a page older than the last checkpoint.
        if (TreePage::page_lsn_of(before) <
            inner_.last_checkpoint_end_lsn()) {
            LogRecord image;
            image.type = LogRecordType::kPageImage;
            image.page_id = guard.page_id();
            image.page_image = before;
            auto appended =
                append_undo_record(inner_, tx_, last_lsn_, image);
            if (!appended) return fail_like<void>(appended);
            inner_.pool.note_page_record(guard.page_id(),
                                         appended.value());
        }
        std::vector<LogSpan> spans = diff_page_spans(before, after);
        if (spans.empty()) return {};
        LogRecord record;
        record.page_id = guard.page_id();
        record.spans = std::move(spans);
        Lsn stamp = 0;
        if (is_data) {
            record.type = LogRecordType::kCLR;
            record.undo_next_lsn = undo_target_;
            auto appended =
                append_undo_record(inner_, tx_, last_lsn_, record);
            if (!appended) return fail_like<void>(appended);
            stamp = appended.value();
            wrote_clr = true;
        } else {
            record.type = LogRecordType::kUpdate;  // tx 0, unchained
            auto appended = inner_.append_log_record(record);
            if (!appended) return fail_like<void>(appended);
            stamp = appended.value();
        }
        inner_.pool.note_page_record(guard.page_id(), stamp);
        TreePage(guard.bytes()).set_page_lsn(stamp);
        guard.mark_dirty();
        return {};
    }

    DbInner& inner_;
    TxId tx_;
    Lsn& last_lsn_;
    Lsn undo_target_;
};

}  // namespace

// ------------------------------------------------------------------
// Analysis (04 sections 2–3, 8)
// ------------------------------------------------------------------

std::expected<LogAnalysis, ErrorState> analyze_log(const LogReader& reader,
                                                   const MetaPage& meta) {
    // The walk starts at the meta page's log start, not the
    // reader's first LSN: segments below the log start that
    // still exist are leftovers of a crashed truncation (03
    // section 5.3) and are never read. The max() covers the
    // opposite skew — a stale meta copy naming a log start
    // whose segments a later checkpoint already unlinked; the
    // reader's first LSN is then the only start the log
    // actually offers.
    const Lsn prefix_start =
        std::max(reader.first_lsn(), meta.log_start_lsn);
    LogAnalysis analysis;
    analysis.scan_start_lsn = prefix_start;
    analysis.valid_log_end = prefix_start;

    if (reader.stream_size() == 0) {
        // No segments at all. A cleanly shut-down database whose
        // segments were removed externally still opens on the DB
        // file alone when the meta page certifies the shutdown
        // and the log it names started at 0 (nothing was ever
        // truncated away). Any other claim the meta page makes
        // about a log that is not there is a contradiction.
        if (meta.clean_shutdown && meta.log_start_lsn == 0) {
            analysis.fast_path = true;
            analysis.valid_log_end = 0;
            analysis.scan_start_lsn = 0;
            analysis.redo_start_lsn = meta.redo_start_lsn;
            analysis.last_checkpoint_end_lsn = meta.last_checkpoint_lsn;
            return analysis;
        }
        if (meta.last_checkpoint_lsn == 0) {
            return analysis;  // an empty log and nothing claimed
        }
        return std::unexpected(ErrorState{Error::Corrupt});
    }

    if (meta.last_checkpoint_lsn != 0 &&
        meta.last_checkpoint_lsn < reader.first_lsn()) {
        // The checkpoint the meta page names has been truncated
        // away: meta and log contradict each other (04 section 2).
        return std::unexpected(ErrorState{Error::Corrupt});
    }

    if (meta.log_start_lsn > reader.stream_size()) {
        // The meta page names a log start beyond the end of the
        // retained stream: segments at or above the log start
        // are missing, which 03 section 5.3 calls corruption
        // (external deletion or filesystem damage), not a
        // truncation leftover.
        return std::unexpected(ErrorState{Error::Corrupt});
    }

    // The prefix walk: the stream is valid only up to the first
    // undecodable record (a torn tail or mid-stream damage ends
    // it — bytes beyond the break are not part of the log,
    // however plausible they look). The EndCheckpoint the meta
    // page names is adopted only if this walk reaches it as a
    // decodable record: a checkpoint beyond a break cannot be
    // substantiated by the log, and analysis then falls back to
    // an unseeded scan of the valid prefix.
    Lsn prefix_end = prefix_start;
    bool named_in_prefix = false;
    {
        auto scanner = reader.scanner_from(prefix_start);
        for (;;) {
            auto item = scanner.next();
            if (!item) return std::unexpected(item.error());
            if (!item.value()) break;
            prefix_end =
                item.value()->lsn + item.value()->decoded.total_length;
            if (item.value()->lsn == meta.last_checkpoint_lsn &&
                item.value()->decoded.record.type ==
                    LogRecordType::kEndCheckpoint) {
                named_in_prefix = true;
            }
        }
    }
    analysis.valid_log_end = prefix_end;

    // Read the EndCheckpoint the meta page names (known to be
    // inside the valid prefix now, so the direct read is sound).
    std::optional<std::pair<Lsn, LogRecord>> named;
    if (meta.last_checkpoint_lsn != 0 && named_in_prefix) {
        auto record = read_record_at(reader, meta.last_checkpoint_lsn);
        if (record && record.value().type == LogRecordType::kEndCheckpoint) {
            named = std::pair{meta.last_checkpoint_lsn, std::move(record).value()};
        }
    }

    // The clean-shutdown fast path (03 section 6.3, 04 section 8):
    // the flag is set, the stream still ends exactly where
    // shutdown left it, and the named checkpoint's snapshots are
    // empty — no transaction was active and no page was dirty,
    // so there is nothing to redo or undo.
    if (named && meta.clean_shutdown &&
        reader.stream_size() == meta.log_end_at_shutdown &&
        named->second.att.empty() && named->second.dpt.empty()) {
        analysis.fast_path = true;
        analysis.valid_log_end = reader.stream_size();
        analysis.scan_start_lsn = named->second.begin_checkpoint_lsn;
        analysis.redo_start_lsn = named->second.redo_start_lsn;
        analysis.last_checkpoint_end_lsn = meta.last_checkpoint_lsn;
        return analysis;
    }

    bool seeded_from_named = false;
    bool reached_named = false;
    if (named) {
        auto adopted = adopt_snapshot(reader, named->second, analysis);
        if (!adopted) return std::unexpected(adopted.error());
        analysis.scan_start_lsn = named->second.begin_checkpoint_lsn;
        analysis.last_checkpoint_end_lsn = meta.last_checkpoint_lsn;
        seeded_from_named = true;
    }

    // The forward scan, with the restart rule of 04 section
    // 4.2: an EndCheckpoint NEWER than the one the scan started
    // from (a checkpoint that completed after the meta page was
    // last published — its End record is durable but the meta
    // page does not name it yet) restarts the scan from that
    // checkpoint's begin LSN with its snapshots as the initial
    // tables. Replacing the tables in place would rewind state:
    // the snapshot describes its begin, and the records between
    // the begin and the End record — written while the fuzzy
    // checkpoint was in flight — have already been applied on
    // top of the older tables by this scan, so only a rescan
    // from the begin classifies them against the snapshot that
    // actually governs them. Restarts chain (each adoption is a
    // strictly newer checkpoint) and are bounded by the number
    // of EndCheckpoint records in the retained log.
    Lsn scan_from = analysis.scan_start_lsn;
    for (;;) {
        bool restart = false;
        auto scanner = reader.scanner_from(scan_from);
        for (;;) {
            auto item = scanner.next();
            if (!item) return std::unexpected(item.error());
            if (!item.value()) break;
            const Lsn lsn = item.value()->lsn;
            const LogRecord& record = item.value()->decoded.record;
            analysis.valid_log_end =
                lsn + item.value()->decoded.total_length;
            if (record.type == LogRecordType::kEndCheckpoint) {
                if (seeded_from_named && lsn == meta.last_checkpoint_lsn) {
                    reached_named = true;
                }
                if (lsn > analysis.last_checkpoint_end_lsn) {
                    const Lsn restart_from = record.begin_checkpoint_lsn;
                    auto adopted = adopt_snapshot(reader, record, analysis);
                    if (!adopted) return std::unexpected(adopted.error());
                    analysis.last_checkpoint_end_lsn = lsn;
                    analysis.scan_start_lsn = restart_from;
                    scan_from = restart_from;
                    restart = true;
                    break;  // rescan from the newer begin
                }
                continue;
            }
            apply_analysis_record(analysis, lsn, record);
        }
        if (!restart) break;
    }
    if (seeded_from_named && !reached_named) {
        // The scan was seeded from the meta page's checkpoint but
        // the valid prefix ends before that checkpoint: the log
        // was damaged below what the meta page certifies.
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    if (analysis.dpt.empty()) {
        analysis.redo_start_lsn = analysis.last_checkpoint_end_lsn;
    } else {
        analysis.redo_start_lsn = analysis.dpt.begin()->second;
        for (const auto& [page, rec_lsn] : analysis.dpt) {
            analysis.redo_start_lsn =
                std::min(analysis.redo_start_lsn, rec_lsn);
        }
    }
    return analysis;
}

std::expected<std::optional<std::pair<Lsn, LogRecord>>, ErrorState>
find_last_end_checkpoint(const LogReader& reader) {
    std::optional<std::pair<Lsn, LogRecord>> last;
    auto scanner = reader.scanner_from(reader.first_lsn());
    for (;;) {
        auto item = scanner.next();
        if (!item) return std::unexpected(item.error());
        if (!item.value()) break;
        if (item.value()->decoded.record.type ==
            LogRecordType::kEndCheckpoint) {
            last = std::pair{item.value()->lsn,
                             std::move(item.value()->decoded.record)};
        }
    }
    return last;
}

// ------------------------------------------------------------------
// Redo + undo (04 sections 5–6)
// ------------------------------------------------------------------

std::expected<void, ErrorState> run_recovery(DbInner& inner,
                                             const LogReader& reader,
                                             const LogAnalysis& analysis) {
    // The losers: ATT entries still Running or Aborting. The
    // Committing ones are winners whose End is merely missing.
    std::set<TxId> losers;
    for (const auto& [tx, state] : analysis.att) {
        if (state.status != AttStatus::kCommitting) losers.insert(tx);
    }

    // The undo-aware range: the reconstruction below needs
    // every record undo can reach, and that reaches further
    // back than redo in one direction and exactly as far as
    // redo in the other. Redo starts at the DPT's minimum
    // recLSN, but a recLSN names only a page's LATEST dirty
    // epoch: a page flushed by a checkpoint and re-dirtied by
    // the same still-open loser has its earlier records below
    // redo_start, and reconstructing the later write's
    // before-image without them restores the loser's own
    // earlier value (an atomicity violation — the earlier
    // write must be undone too, which the chain walk below
    // does once its key effect is known). Undo's chains reach
    // back to each loser's first record. The lists are
    // therefore built over [undo_floor, valid_end) with
    // undo_floor = min(redo_start, smallest first_lsn over the
    // losers), bounded below by the retained log's start. The
    // redo_start term is not redundant: a winner's records on a
    // loser page can sit between the page's recLSN and the
    // loser's first record (the winner wrote the same key
    // first, in the same epoch), and the replay must pass
    // through them to derive the loser's true before-image —
    // the anchor-completeness argument is the same one redo
    // uses (a record not reflected in an anchor is at or after
    // its page's recLSN). The truncation bound's ATT term
    // guarantees a loser's first record is never truncated
    // away, so the floor is a record the log still holds.
    // Redo's own range is unchanged. The lists hold every page
    // a loser touched (all transactions' records for those
    // pages — the reconstruction replays the winners' records
    // too), plus the set of losers that already have an Abort
    // record in the range.
    Lsn undo_floor = analysis.redo_start_lsn;
    for (const TxId tx : losers) {
        const TxAttState& state = analysis.att.at(tx);
        const Lsn first =
            state.first_lsn != 0 ? state.first_lsn : state.last_lsn;
        if (first != 0) undo_floor = std::min(undo_floor, first);
    }
    undo_floor = std::max(undo_floor, reader.first_lsn());
    std::map<PageId, std::vector<std::pair<Lsn, LogRecord>>> page_records;
    std::set<TxId> has_abort;
    if (!losers.empty()) {
        std::set<PageId> loser_pages;
        auto scanner = reader.scanner_from(undo_floor);
        for (;;) {
            auto item = scanner.next();
            if (!item) return std::unexpected(item.error());
            if (!item.value()) break;
            const LogRecord& record = item.value()->decoded.record;
            if (record.type == LogRecordType::kAbort &&
                losers.contains(record.tx_id)) {
                has_abort.insert(record.tx_id);
            }
            if (touches_page(record) && losers.contains(record.tx_id)) {
                loser_pages.insert(record.page_id);
            }
        }
        auto scanner2 = reader.scanner_from(undo_floor);
        for (;;) {
            auto item = scanner2.next();
            if (!item) return std::unexpected(item.error());
            if (!item.value()) break;
            const Lsn lsn = item.value()->lsn;
            const LogRecord& record = item.value()->decoded.record;
            if (touches_page(record) && loser_pages.contains(record.page_id)) {
                page_records[record.page_id].push_back({lsn, record});
            }
        }
    }

    // Undo anchors: the pre-redo disk image of each loser page,
    // captured BEFORE redo modifies anything. A page whose fetch
    // fails here is torn or missing — it then has no disk anchor
    // and the rebuild must start from a PageImage (or fail).
    struct Anchor {
        bool present = false;
        PageImage image{};
        Lsn stamp = 0;
    };
    std::map<PageId, Anchor> disk_anchor;
    for (const auto& [page, list] : page_records) {
        Anchor anchor;
        auto guard = inner.pool.fetch(page, LatchMode::kRead);
        if (guard) {
            const auto bytes = guard.value().bytes();
            std::copy(bytes.begin(), bytes.end(), anchor.image.begin());
            anchor.stamp = TreePage::page_lsn_of(anchor.image);
            anchor.present = true;
        }
        disk_anchor[page] = anchor;
    }

    // ---- Redo: repeat history from the DPT's minimum recLSN.
    {
        auto scanner = reader.scanner_from(analysis.redo_start_lsn);
        for (;;) {
            auto item = scanner.next();
            if (!item) return std::unexpected(item.error());
            if (!item.value()) break;
            const Lsn lsn = item.value()->lsn;
            const LogRecord& record = item.value()->decoded.record;
            if (!touches_page(record)) continue;
            const auto dit = analysis.dpt.find(record.page_id);
            if (dit == analysis.dpt.end() || lsn < dit->second) continue;
            auto applied = apply_forward(inner, lsn, record);
            if (!applied) return applied;
        }
    }

    // ---- Undo, part 1: reconstruct each loser record's
    // key-level effect. For every loser page, replay its record
    // list from the OLDEST anchor — the earliest of the pre-redo
    // disk image (at its stamp) and the list's PageImages (at
    // their LSNs) — parsing the leaf cells before and after each
    // loser Update. The oldest anchor matters: a page written
    // back before the crash can already contain a loser's
    // change (its record sits below the disk stamp), and only
    // an anchor older than that record — in practice the FPI
    // PageImage the change's epoch began with — lets the replay
    // see the change happen. The list reaches back to the
    // losers' first records (see undo_floor above), so a page
    // re-dirtied across a checkpoint contributes every epoch's
    // records and epoch-opening PageImages, not just the latest
    // epoch's. Records at or below the anchor are already
    // reflected in it; a loser Update on a page that is not a
    // leaf at that point is structural and has no key effect.
    std::map<Lsn, std::vector<KeyChange>> key_changes;
    for (const auto& [page, list] : page_records) {
        PageImage state;
        Lsn state_lsn = 0;
        bool have_anchor = false;
        if (disk_anchor[page].present) {
            state = disk_anchor[page].image;
            state_lsn = disk_anchor[page].stamp;
            have_anchor = true;
        }
        for (const auto& [lsn, record] : list) {
            if (record.type == LogRecordType::kPageImage &&
                (!have_anchor || lsn < state_lsn)) {
                state = record.page_image;
                state_lsn = lsn;
                have_anchor = true;
            }
        }
        if (!have_anchor) {
            // No disk state and no PageImage: redo has already
            // failed on this page if it was torn (an Update it
            // could not apply), so reaching here means every
            // record was skippable — nothing to reconstruct.
            continue;
        }
        for (const auto& [lsn, record] : list) {
            if (lsn <= state_lsn) continue;
            const bool reconstruct =
                record.type == LogRecordType::kUpdate &&
                record.tx_id != 0 && losers.contains(record.tx_id) &&
                TreePage(state).type() == PageType::kLeaf;
            std::map<std::string, std::vector<std::byte>> cells_before;
            if (reconstruct) cells_before = leaf_cells_of(state);
            if (record.type == LogRecordType::kPageImage ||
                record.type == LogRecordType::kPageRewrite) {
                state = record.page_image;
            } else if (record.type == LogRecordType::kUpdate ||
                       record.type == LogRecordType::kCLR) {
                auto spliced =
                    splice_spans(state, record, /*forward=*/true);
                if (!spliced) return fail_like<void>(spliced);
                state = spliced.value();
            }
            TreePage(state).set_page_lsn(lsn);
            if (!reconstruct) continue;
            const auto cells_after = leaf_cells_of(state);
            std::vector<KeyChange> changes;
            for (const auto& [key, value] : cells_after) {
                const auto it = cells_before.find(key);
                if (it == cells_before.end()) {
                    changes.push_back(KeyChange{key, std::nullopt});
                } else if (it->second != value) {
                    changes.push_back(KeyChange{key, it->second});
                }
            }
            for (const auto& [key, value] : cells_before) {
                if (!cells_after.contains(key)) {
                    changes.push_back(KeyChange{key, value});
                }
            }
            if (!changes.empty()) {
                key_changes[lsn] = std::move(changes);
            }
        }
    }

    // ---- Undo, part 2: the chain walk (04 section 6.1's global
    // order). Loser Updates with a reconstructed key effect are
    // undone through the tree as the walk reaches them; the
    // CLRs the sink appends carry the walk's progress (their
    // undoNextLSN is the undone record's prevLSN), so a crash
    // here resumes exactly where this walk stopped — the
    // resumed walk re-derives the same key changes, finds the
    // ones already undone to be no-ops, and continues.
    if (!losers.empty()) {
        std::map<TxId, Lsn> next_of;
        std::map<TxId, Lsn> last_of;
        std::priority_queue<std::pair<Lsn, TxId>> heap;
        for (const TxId tx : losers) {
            const TxAttState& state = analysis.att.at(tx);
            next_of[tx] = state.undo_next_lsn;
            last_of[tx] = state.last_lsn;
            if (state.undo_next_lsn != 0) heap.push({state.undo_next_lsn, tx});
        }
        while (!heap.empty()) {
            const auto [lsn, tx] = heap.top();
            heap.pop();
            if (next_of[tx] != lsn) continue;  // stale heap entry
            auto record = read_record_at(reader, lsn);
            if (!record) return fail_like<void>(record);
            const LogRecord& current = record.value();
            if (current.tx_id != tx) {
                return std::unexpected(ErrorState{Error::Corrupt});
            }
            Lsn next = 0;
            switch (current.type) {
                case LogRecordType::kCLR:
                    next = current.undo_next_lsn;
                    break;
                case LogRecordType::kPageImage:
                case LogRecordType::kPageRewrite:
                    next = current.prev_lsn;
                    break;
                case LogRecordType::kAbort:
                    has_abort.insert(tx);
                    next = current.prev_lsn;
                    break;
                case LogRecordType::kUpdate: {
                    next = current.prev_lsn;
                    const auto changes_it = key_changes.find(lsn);
                    if (changes_it == key_changes.end()) {
                        // No key-level effect (a structural
                        // record, or an effect already baked
                        // into the reconstruction anchor): a
                        // pure chain step.
                        break;
                    }
                    // Undo this record's key changes through
                    // the tree, in reverse order, each with a
                    // CLR sink chained to this record's prevLSN.
                    // A change whose effect is already absent
                    // (a previous recovery's undo, interrupted)
                    // produces an empty diff or a NotFound
                    // erase — both are completion, and the
                    // fallback CLR below still advances the
                    // chain.
                    Tree tree(inner);
                    for (auto ci = changes_it->second.rbegin();
                         ci != changes_it->second.rend(); ++ci) {
                        RecoveryUndoSink sink(inner, tx, last_of[tx],
                                              current.prev_lsn);
                        std::expected<void, ErrorState> applied;
                        if (ci->before.has_value()) {
                            applied = tree.put(
                                std::string_view(ci->key),
                                std::span<const std::byte>(
                                    ci->before->data(),
                                    ci->before->size()),
                                sink);
                        } else {
                            applied = tree.erase(
                                std::string_view(ci->key), sink);
                            if (!applied &&
                                applied.error().error ==
                                    Error::NotFound) {
                                applied = {};
                            }
                        }
                        if (!applied) {
                            return fail_like<void>(applied);
                        }
                        if (!sink.wrote_clr) {
                            LogRecord fallback;
                            fallback.type = LogRecordType::kCLR;
                            fallback.page_id = current.page_id;
                            fallback.undo_next_lsn = current.prev_lsn;
                            auto appended = append_undo_record(
                                inner, tx, last_of[tx], fallback);
                            if (!appended) {
                                return fail_like<void>(appended);
                            }
                        }
                        if (sink.split_happened) {
                            // Close the nested top action the
                            // undo's own split opened (03
                            // section 2.6): a dummy CLR of
                            // transaction 0.
                            LogRecord dummy;
                            dummy.type = LogRecordType::kCLR;
                            dummy.page_id = 0;
                            dummy.undo_next_lsn = 0;
                            auto appended =
                                inner.append_log_record(dummy);
                            if (!appended) {
                                return fail_like<void>(appended);
                            }
                        }
                    }
                    break;
                }
                default:
                    // A Commit/End/checkpoint record inside a
                    // loser's chain: the log contradicts itself.
                    return std::unexpected(ErrorState{Error::Corrupt});
            }
            next_of[tx] = next;
            if (next != 0) heap.push({next, tx});
        }

        // Close the losers: Abort (when the chain holds none) and
        // End for each, chained from their last walked record.
        for (const TxId tx : losers) {
            if (!has_abort.contains(tx)) {
                LogRecord abort;
                abort.type = LogRecordType::kAbort;
                auto appended =
                    append_undo_record(inner, tx, last_of[tx], abort);
                if (!appended) return fail_like<void>(appended);
            }
            LogRecord end;
            end.type = LogRecordType::kEnd;
            auto appended = append_undo_record(inner, tx, last_of[tx], end);
            if (!appended) return fail_like<void>(appended);
        }
    }
    // Winners that were Committing get their missing End.
    for (const auto& [tx, state] : analysis.att) {
        if (state.status != AttStatus::kCommitting) continue;
        Lsn last = state.last_lsn;
        LogRecord end;
        end.type = LogRecordType::kEnd;
        auto appended = append_undo_record(inner, tx, last, end);
        if (!appended) return fail_like<void>(appended);
    }

    // The recovery-end checkpoint (04 section 6.4): makes the
    // recovered state the new restart point and sets the FPI
    // reference point for the session that follows.
    return inner.take_checkpoint(/*clean_shutdown=*/false);
}

}  // namespace jomodb
