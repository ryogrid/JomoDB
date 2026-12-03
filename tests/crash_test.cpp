// Phase 3 crash harness: the committed-prefix model under
// kill -9. For each seed, a helper process runs random
// transactions against a fresh database; the driver kills it with
// SIGKILL after a random number of acknowledged commits (or lets
// it finish), reopens the database, and checks that the visible
// state is exactly the model of acknowledged commits — plus,
// atomically, the one in-flight commit whose ACK may have been
// lost to the kill. A scripted scenario (steal) verifies undo of
// a loser whose dirty pages really reached the DB file.
//
// Usage: jomodb-crash-test [seed_count]   (default 120)

#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <map>
#include <string>
#include <vector>

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include "jomodb/jomodb.hpp"
#include "test_cleanup.hpp"

namespace {

int failures = 0;

#define CHECK(cond)                                                     \
    do {                                                                \
        if (!(cond)) {                                                  \
            std::fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__,          \
                         __LINE__, #cond);                              \
            ++failures;                                                 \
        }                                                               \
    } while (0)

using namespace jomodb;
using Model = std::map<std::string, std::string>;

std::string helper_path(const char* argv0) {
    const auto sibling =
        std::filesystem::path(argv0).parent_path() / "jomodb-crash-helper";
    if (std::filesystem::exists(sibling)) return sibling.string();
    return "./jomodb-crash-helper";
}

std::string scratch_path(int seed) {
    return "/tmp/jomodb-crash-" +
           std::to_string(static_cast<long>(::getpid())) + "-" +
           std::to_string(seed) + ".db";
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
}

struct Intent {
    int seq = -1;
    bool commit = false;
    std::vector<std::pair<std::string, std::string>> ops;  // DEL marker
};

void apply_intent(Model& model, const Intent& intent) {
    for (const auto& [key, value] : intent.ops) {
        if (value == "DEL") {
            model.erase(key);
        } else {
            model[key] = value;
        }
    }
}

// Parses one complete protocol line; returns false if it is not a
// protocol line (partial tail lines never reach here — the caller
// only feeds newline-terminated lines).
bool parse_line(const std::string& line, Model& model, Intent& pending,
                bool& have_pending, int& ack_count) {
    if (line.rfind("TXN ", 0) == 0) {
        Intent intent;
        char kind = 0;
        int offset = 0;
        if (std::sscanf(line.c_str(), "TXN %d %c%n", &intent.seq, &kind,
                        &offset) != 2) {
            return false;
        }
        intent.commit = (kind == 'C');
        const char* p = line.c_str() + offset;
        while (*p == ' ') {
            ++p;
            const char* eq = std::strchr(p, '=');
            if (!eq) return false;
            const char* sp = std::strchr(eq, ' ');
            const std::string key(p, static_cast<std::size_t>(eq - p));
            const std::string value(
                eq + 1, sp ? static_cast<std::size_t>(sp - (eq + 1))
                           : std::strlen(eq + 1));
            intent.ops.emplace_back(key, value);
            p = sp ? sp : eq + std::strlen(eq + 1);
        }
        pending = std::move(intent);
        have_pending = true;
        return true;
    }
    if (line.rfind("ACK ", 0) == 0) {
        int seq = -1;
        if (std::sscanf(line.c_str(), "ACK %d", &seq) != 1) return false;
        CHECK(have_pending && pending.seq == seq && pending.commit);
        if (have_pending) {
            apply_intent(model, pending);
            have_pending = false;
        }
        ++ack_count;
        return true;
    }
    if (line.rfind("DONE ", 0) == 0) {
        int seq = -1;
        if (std::sscanf(line.c_str(), "DONE %d", &seq) != 1) return false;
        CHECK(have_pending && pending.seq == seq && !pending.commit);
        have_pending = false;
        return true;
    }
    return line == "FIN" || line == "STOLEN";
}

Model read_all(Db& db) {
    Model out;
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return out;
    auto entries = tx.value().scan_range("", "");
    CHECK(entries.has_value());
    if (entries) {
        for (const auto& entry : entries.value()) {
            out[entry.key] = {reinterpret_cast<const char*>(
                                   entry.value.data()),
                               entry.value.size()};
        }
    }
    CHECK(tx.value().commit().has_value());
    return out;
}

void check_seed(const std::string& helper, int seed) {
    const std::string base = scratch_path(seed);
    cleanup(base);
    constexpr int kTxCount = 30;
    // Deterministic per-seed kill point: after this many ACKs
    // (kTxCount+1 = never: let the helper finish).
    std::uint64_t lcg =
        static_cast<std::uint64_t>(seed) * 2654435761u + 97;
    auto rnd = [&lcg] {
        lcg = lcg * 6364136223846793005ull + 1442695040888963407ull;
        return lcg >> 33;
    };
    const int kill_after = static_cast<int>(rnd() % (kTxCount + 2));

    int pipe_fds[2];
    CHECK(::pipe(pipe_fds) == 0);
    const pid_t pid = ::fork();
    CHECK(pid >= 0);
    if (pid == 0) {
        ::dup2(pipe_fds[1], STDOUT_FILENO);
        ::close(pipe_fds[0]);
        ::close(pipe_fds[1]);
        ::execl(helper.c_str(), helper.c_str(), "run", base.c_str(),
                std::to_string(seed).c_str(),
                std::to_string(kTxCount).c_str(), "6",
                static_cast<char*>(nullptr));
        ::_exit(127);
    }
    ::close(pipe_fds[1]);

    Model model;
    Intent pending;
    bool have_pending = false;
    int ack_count = 0;
    bool saw_any_line = false;
    std::string buffered;
    bool killed = false;
    bool eof = false;
    // Read until EOF (helper finished or was killed), killing the
    // helper once kill_after ACKs have been seen. A generous poll
    // timeout guards against a hung helper.
    int idle_polls = 0;
    while (!eof) {
        if (!killed && ack_count >= kill_after) {
            ::kill(pid, SIGKILL);
            killed = true;
        }
        pollfd pfd{pipe_fds[0], POLLIN, 0};
        const int ready = ::poll(&pfd, 1, /*timeout_ms=*/100);
        if (ready < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (ready == 0) {
            if (++idle_polls > 200) {  // 20 s without output: hung
                ::kill(pid, SIGKILL);
                killed = true;
                if (idle_polls > 220) break;
            }
            continue;
        }
        idle_polls = 0;
        char chunk[4096];
        const ssize_t n = ::read(pipe_fds[0], chunk, sizeof(chunk));
        if (n < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (n == 0) {
            eof = true;
            break;
        }
        buffered.append(chunk, static_cast<std::size_t>(n));
        std::size_t newline;
        while ((newline = buffered.find('\n')) != std::string::npos) {
            const std::string line = buffered.substr(0, newline);
            buffered.erase(0, newline + 1);
            saw_any_line = true;
            CHECK(parse_line(line, model, pending, have_pending,
                             ack_count));
        }
    }
    ::close(pipe_fds[0]);
    int status = 0;
    ::waitpid(pid, &status, 0);
    if (!killed) {
        // The helper ran to completion: it must have exited
        // cleanly (its _exit(0) after FIN).
        CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    }

    auto db = Db::open(base);
    if (!db) {
        // Killed during database creation (both files not yet
        // written): no transaction can have been acknowledged, so
        // there is nothing to verify.
        CHECK(!saw_any_line);
        CHECK(db.error().error == Error::Corrupt);
        cleanup(base);
        return;
    }
    const Model visible = read_all(db.value());
    Model with_pending = model;
    if (have_pending && pending.commit) apply_intent(with_pending, pending);
    if (visible != model && visible != with_pending) {
        std::fprintf(stderr,
                     "seed %d: visible state matches neither the "
                     "committed model nor model+in-flight commit\n",
                     seed);
        std::fprintf(stderr, "  model (%zu):", model.size());
        for (const auto& [k, v] : model) {
            std::fprintf(stderr, " %s=%s", k.c_str(), v.c_str());
        }
        std::fprintf(stderr, "\n  visible (%zu):", visible.size());
        for (const auto& [k, v] : visible) {
            std::fprintf(stderr, " %s=%s", k.c_str(), v.c_str());
        }
        std::fprintf(stderr, "\n");
        ++failures;
    }
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
}

void check_steal(const std::string& helper) {
    const std::string base = scratch_path(0);
    cleanup(base);
    const pid_t pid = ::fork();
    CHECK(pid >= 0);
    if (pid == 0) {
        // The steal protocol output is verbose (400-byte values);
        // the driver checks the database, not the lines.
        const int devnull = ::open("/dev/null", O_WRONLY);
        if (devnull >= 0) ::dup2(devnull, STDOUT_FILENO);
        ::execl(helper.c_str(), helper.c_str(), "steal", base.c_str(),
                "4", static_cast<char*>(nullptr));
        ::_exit(127);
    }
    int status = 0;
    ::waitpid(pid, &status, 0);
    CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 0);

    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) {
        cleanup(base);
        return;
    }
    const Model visible = read_all(db.value());
    // The committed base state is intact...
    CHECK(visible.count("shared") && visible.at("shared") == "base");
    CHECK(visible.size() == 61);  // shared + 60 afill keys
    for (int i = 0; i < 60; ++i) {
        char key[16];
        std::snprintf(key, sizeof(key), "afill%02d", i);
        CHECK(visible.count(key) == 1);
    }
    // ...and the loser's stolen writes are all undone.
    CHECK(visible.count("bonly") == 0);
    for (int i = 0; i < 60; ++i) {
        char key[16];
        std::snprintf(key, sizeof(key), "bfill%02d", i);
        CHECK(visible.count(key) == 0);
    }
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
}

}  // namespace

int main(int argc, char** argv) {
    const std::string helper = helper_path(argv[0]);
    const int seed_count = argc > 1 ? std::atoi(argv[1]) : 120;
    check_steal(helper);
    for (int seed = 1; seed <= seed_count; ++seed) {
        check_seed(helper, seed);
    }
    if (failures == 0) {
        std::printf("crash_test: all checks passed (%d seeds)\n",
                    seed_count);
        return 0;
    }
    std::fprintf(stderr, "crash_test: %d failure(s)\n", failures);
    return 1;
}
