// Crash-harness helper (Phase 3): a separate process the driver
// (crash_test.cpp) kills with SIGKILL at random points. It never
// calls Db::shutdown and always leaves via _exit, so process death
// here is indistinguishable from a crash for the database: dirty
// buffer-pool pages are lost, whatever WAL the log manager wrote
// (and commit fsynced) remains.
//
// Protocol on stdout, one line per event, flushed immediately:
//   TXN <seq> C|R <key>=<value> [<key>=DEL ...]   (intent, before
//                                                  the ops run)
//   ACK <seq>                                     (commit durable)
//   DONE <seq>                                    (rollback done)
//   FIN                                           (run finished)
// The driver applies ACKed intents to its model; a transaction
// with an intent line but no ACK may or may not be visible after
// recovery (its Commit record may have reached the file), but
// only atomically — all of its ops or none.
//
// Modes:
//   run   <dbpath> <seed> <txcount> <frames>   random workload
//   steal <dbpath> <frames>                    scripted stolen-page
//                                              loser scenario

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

#include <unistd.h>

#include "jomodb/jomodb.hpp"

namespace {

using namespace jomodb;

void emit(const std::string& line) {
    std::fputs(line.c_str(), stdout);
    std::fputc('\n', stdout);
    std::fflush(stdout);
}

[[noreturn]] void die(const char* what, const std::expected<void, ErrorState>& r) {
    std::fprintf(stderr, "crash-helper: %s failed: %s\n", what,
                 r.has_value() ? "<value>" : to_string(r.error().error));
    ::_exit(3);
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

// splitmix64: small deterministic PRNG, identical across runs.
struct Rng {
    std::uint64_t state;
    std::uint64_t next() {
        state += 0x9E3779B97F4A7C15ull;
        std::uint64_t z = state;
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
        return z ^ (z >> 31);
    }
    std::uint64_t below(std::uint64_t n) { return next() % n; }
};

struct Op {
    std::string key;
    std::string value;  // empty + is_delete = deletion
    bool is_delete = false;
};

void run_ops(Db& db, const std::vector<Op>& ops, bool commit_it,
             int seq) {
    std::string intent = "TXN " + std::to_string(seq) +
                         (commit_it ? " C" : " R");
    for (const Op& op : ops) {
        intent += " " + op.key + "=" + (op.is_delete ? "DEL" : op.value);
    }
    emit(intent);
    auto tx = db.begin();
    if (!tx) {
        std::fprintf(stderr, "crash-helper: begin failed\n");
        ::_exit(3);
    }
    for (const Op& op : ops) {
        std::expected<void, ErrorState> applied =
            op.is_delete
                ? tx.value().delete_(op.key)
                : tx.value().put(op.key, bytes_of(op.value));
        // Deleting a key that does not exist is NotFound, which is
        // a successful no-op for the model (the key stays absent).
        if (!applied && !(op.is_delete &&
                          applied.error().error == Error::NotFound)) {
            die("op", applied);
        }
    }
    if (commit_it) {
        auto committed = tx.value().commit();
        if (!committed) die("commit", committed);
        emit("ACK " + std::to_string(seq));
    } else {
        auto rolled = tx.value().rollback();
        if (!rolled) die("rollback", rolled);
        emit("DONE " + std::to_string(seq));
    }
}

int run_mode(const char* path, std::uint64_t seed, int tx_count,
             std::size_t frames) {
    auto db = Db::open_with_options(path, Options{.frame_count = frames});
    if (!db) {
        std::fprintf(stderr, "crash-helper: open failed: %s\n",
                     to_string(db.error().error));
        return 3;
    }
    Rng rng{seed * 0x9E3779B97F4A7C15ull + 0x1234567ull};
    for (int seq = 0; seq < tx_count; ++seq) {
        const bool commit_it = (seq % 7 != 3);  // every 7th rolls back
        const int nops = 1 + static_cast<int>(rng.below(3));
        std::vector<Op> ops;
        for (int i = 0; i < nops; ++i) {
            Op op;
            char key[8];
            std::snprintf(key, sizeof(key), "k%02d",
                          static_cast<int>(rng.below(24)));
            op.key = key;
            op.is_delete = rng.below(5) == 0;
            op.value = "v" + std::to_string(seq) + "_" +
                       std::to_string(i);
            ops.push_back(std::move(op));
        }
        run_ops(db.value(), ops, commit_it, seq);
    }
    emit("FIN");
    return 0;
}

// The stolen-page scenario: tx A commits a base value plus filler;
// tx B (never finished) overwrites the base key and adds its own
// filler — with a tiny buffer pool B's dirty pages are written
// back (stolen) before the "crash", so only recovery's undo can
// remove B's effects.
int steal_mode(const char* path, std::size_t frames) {
    auto db = Db::open_with_options(path, Options{.frame_count = frames});
    if (!db) {
        std::fprintf(stderr, "crash-helper: open failed: %s\n",
                     to_string(db.error().error));
        return 3;
    }
    const std::string filler(400, 'f');
    {
        std::vector<Op> ops;
        ops.push_back(Op{"shared", "base", false});
        for (int i = 0; i < 60; ++i) {
            char key[16];
            std::snprintf(key, sizeof(key), "afill%02d", i);
            ops.push_back(Op{key, filler, false});
        }
        run_ops(db.value(), ops, /*commit_it=*/true, /*seq=*/0);
    }
    {
        std::vector<Op> ops;
        ops.push_back(Op{"shared", "loser", false});
        ops.push_back(Op{"bonly", "yes", false});
        for (int i = 0; i < 60; ++i) {
            char key[16];
            std::snprintf(key, sizeof(key), "bfill%02d", i);
            ops.push_back(Op{key, filler, false});
        }
        // Intent only: the transaction is left active at _exit.
        std::string intent = "TXN 1 C";
        for (const Op& op : ops) intent += " " + op.key + "=" + op.value;
        emit(intent);
        auto tx = db.value().begin();
        if (!tx) return 3;
        for (const Op& op : ops) {
            auto applied = tx.value().put(op.key, bytes_of(op.value));
            if (!applied) die("steal put", applied);
        }
        emit("STOLEN");
    }
    return 0;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc >= 2 && std::strcmp(argv[1], "run") == 0 && argc == 6) {
        const int rc = run_mode(argv[2],
                                std::strtoull(argv[3], nullptr, 10),
                                std::atoi(argv[4]),
                                static_cast<std::size_t>(
                                    std::strtoull(argv[5], nullptr, 10)));
        ::_exit(rc);  // no Db::shutdown, no destructors: a crash
    }
    if (argc >= 2 && std::strcmp(argv[1], "steal") == 0 && argc == 4) {
        const int rc = steal_mode(argv[2],
                                  static_cast<std::size_t>(std::strtoull(
                                      argv[3], nullptr, 10)));
        ::_exit(rc);
    }
    std::fprintf(stderr, "usage: %s run <db> <seed> <txs> <frames> | "
                         "steal <db> <frames>\n",
                 argv[0]);
    return 2;
}
