// jomodb-cli — the JomoDB REPL client (jomodb-design/08-client-repl.md).
//
// A single-threaded read-eval-print loop holding at most one Db and
// at most one active Tx. Line input is plain std::getline (decision
// D7: the std-only constraint R2 covers the client, and the standard
// library has no line-editing facility). The prompt is shown only
// when stdin is a terminal, so scripted input over a pipe — how the
// end-to-end tests drive the client — produces clean output.

#include <cstdio>
#include <filesystem>
#include <iostream>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>

#include <unistd.h>  // isatty

#include "jomodb/jomodb.hpp"

namespace {

using namespace jomodb;

// The text printed after the bracketed enumerator name when a
// library call fails (08 section 3). Only the TxAborted wording is
// fixed by the design; the rest are short descriptions of the code.
const char* error_message(Error e) noexcept {
    switch (e) {
        case Error::NotFound: return "not found";
        case Error::TxAborted:
            return "transaction aborted and rolled back";
        case Error::TxNotActive: return "transaction is not active";
        case Error::DbClosed: return "database is closed";
        case Error::InvalidArgument: return "invalid argument";
        case Error::KeyTooLarge: return "key too large";
        case Error::ValueTooLarge: return "value too large";
        case Error::BufferFull:
            return "buffer pool full; transaction aborted and rolled back";
        case Error::Io: return "I/O error";
        case Error::Corrupt: return "database is corrupt";
    }
    return "unknown error";
}

void print_error(Error e) {
    std::cout << '[' << to_string(e) << "] " << error_message(e) << '\n';
}

// Whether an error returned by a Tx method ends the transaction
// (07 section 3): success and NotFound leave it alive, and the
// argument-validation errors are detected before any change is
// made, so they leave it active and untouched; every other error
// means the transaction was aborted and rolled back.
bool finishes_transaction(Error e) noexcept {
    switch (e) {
        case Error::NotFound:
        case Error::InvalidArgument:
        case Error::KeyTooLarge:
        case Error::ValueTooLarge:
            return false;
        default:
            return true;
    }
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

std::string text_of(const std::vector<std::byte>& bytes) {
    return {reinterpret_cast<const char*>(bytes.data()), bytes.size()};
}

// Splits off the first whitespace-delimited token of `text` and
// advances `text` past the token and any following separators, so
// the remainder is the rest of the line verbatim (for put, that
// remainder is the value, spaces included).
std::string_view take_token(std::string_view& text) {
    const std::size_t begin = text.find_first_not_of(" \t");
    if (begin == std::string_view::npos) {
        text = {};
        return {};
    }
    const std::size_t end = text.find_first_of(" \t", begin);
    const std::string_view token =
        text.substr(begin, end == std::string_view::npos
                               ? std::string_view::npos
                               : end - begin);
    text = end == std::string_view::npos ? std::string_view{}
                                         : text.substr(end);
    const std::size_t rest = text.find_first_not_of(" \t");
    text = rest == std::string_view::npos ? std::string_view{}
                                          : text.substr(rest);
    return token;
}

class Repl {
  public:
    explicit Repl(Db db) : db_(std::move(db)) {}

    // Runs the loop until quit/exit or EOF; returns the exit code.
    int run() {
        const bool interactive = ::isatty(STDIN_FILENO) != 0;
        std::string line;
        while (true) {
            if (interactive) std::cout << "jomodb> ";
            // Flush so a scripted driver sees each response before
            // the loop blocks waiting for the next line.
            std::cout << std::flush;
            if (!std::getline(std::cin, line)) break;  // EOF
            // Tolerate CRLF-scripted input: getline stops at '\n'
            // and would leave a trailing '\r' attached to the last
            // token, making every command unrecognisable.
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (!dispatch(line)) break;  // quit / exit
        }
        shutdown();
        std::cout << "bye\n";
        return 0;
    }

  private:
    // Returns false when the session should end (quit / exit).
    bool dispatch(std::string_view line) {
        const std::string_view cmd = take_token(line);
        if (cmd.empty()) return true;  // blank line
        if (cmd == "quit" || cmd == "exit") return false;
        if (cmd == "help") {
            print_help();
        } else if (cmd == "begin") {
            do_begin();
        } else if (cmd == "commit") {
            do_commit();
        } else if (cmd == "rollback") {
            do_rollback();
        } else if (cmd == "put" || cmd == "get" || cmd == "del" ||
                   cmd == "scan") {
            if (!tx_) {
                std::cout << "error: no active transaction (use "
                             "'begin')\n";
            } else if (cmd == "put") {
                do_put(line);
            } else if (cmd == "get") {
                do_get(line);
            } else if (cmd == "del") {
                do_del(line);
            } else {
                do_scan(line);
            }
        } else {
            std::cout << "error: unknown command '" << cmd << "'\n";
        }
        return true;
    }

    static void print_help() {
        std::cout
            << "commands:\n"
               "  begin              start a transaction\n"
               "  put <key> <value>  insert or overwrite an entry "
               "(the value may contain spaces)\n"
               "  get <key>          print an entry's value\n"
               "  del <key>          delete an entry\n"
               "  scan [start] [end] list entries with start <= key "
               "< end\n"
               "  commit             commit the active transaction\n"
               "  rollback           roll back the active transaction\n"
               "  help               print this list\n"
               "  quit               roll back any active transaction "
               "and exit\n";
    }

    void do_begin() {
        if (tx_) {
            std::cout << "error: transaction already active\n";
            return;
        }
        auto result = db_.begin();
        if (!result) {
            print_error(result.error().error);
            return;
        }
        tx_.emplace(std::move(result).value());
        std::cout << "ok\n";
    }

    void do_put(std::string_view rest) {
        const std::string_view key = take_token(rest);
        if (key.empty()) {
            std::cout << "error: usage: put <key> <value...>\n";
            return;
        }
        // Everything after the key is the value (08 section 3).
        auto result = tx_->put(key, bytes_of(rest));
        if (result) {
            std::cout << "ok\n";
        } else {
            report_tx_error(result.error().error);
        }
    }

    void do_get(std::string_view rest) {
        const std::string_view key = take_token(rest);
        if (key.empty()) {
            std::cout << "error: usage: get <key>\n";
            return;
        }
        auto result = tx_->get(key);
        if (result) {
            std::cout << text_of(result.value()) << '\n';
        } else if (result.error().error == Error::NotFound) {
            std::cout << "(not found)\n";
        } else {
            report_tx_error(result.error().error);
        }
    }

    void do_del(std::string_view rest) {
        const std::string_view key = take_token(rest);
        if (key.empty()) {
            std::cout << "error: usage: del <key>\n";
            return;
        }
        auto result = tx_->delete_(key);
        if (result) {
            std::cout << "ok\n";
        } else if (result.error().error == Error::NotFound) {
            std::cout << "(not found)\n";
        } else {
            report_tx_error(result.error().error);
        }
    }

    void do_scan(std::string_view rest) {
        // scan, scan <start>, or scan <start> <end> (08 section 3);
        // empty bounds are the API's open-ended forms.
        const std::string_view start = take_token(rest);
        const std::string_view end = take_token(rest);
        auto result = tx_->scan_range(start, end);
        if (!result) {
            report_tx_error(result.error().error);
            return;
        }
        for (const Entry& entry : result.value()) {
            std::cout << entry.key << " = " << text_of(entry.value)
                      << '\n';
        }
        std::cout << '(' << result.value().size() << " entries)\n";
    }

    void do_commit() {
        if (!tx_) {
            std::cout << "error: no active transaction (use "
                         "'begin')\n";
            return;
        }
        auto result = tx_->commit();
        tx_.reset();  // commit ends the transaction either way
        if (result) {
            std::cout << "ok\n";
        } else {
            print_error(result.error().error);
        }
    }

    void do_rollback() {
        if (!tx_) {
            std::cout << "error: no active transaction (use "
                         "'begin')\n";
            return;
        }
        auto result = tx_->rollback();
        tx_.reset();  // rollback ends the transaction either way
        if (result) {
            std::cout << "ok\n";
        } else {
            print_error(result.error().error);
        }
    }

    // Prints a Tx operation's error and drops the handle when the
    // error finished the transaction (07 section 3).
    void report_tx_error(Error e) {
        print_error(e);
        if (finishes_transaction(e)) tx_.reset();
    }

    // quit / EOF: explicitly roll back any active transaction, then
    // shut the Db down gracefully (which leaves a CHECKPOINT
    // record in the WAL and closes the files, 08 section 3). The
    // call prints nothing, so session transcripts are unchanged.
    void shutdown() {
        if (tx_) {
            (void)tx_->rollback();
            tx_.reset();
        }
        (void)db_.shutdown();
    }

    Db db_;
    std::optional<Tx> tx_;
};

}  // namespace

int main(int argc, char** argv) {
    // jomodb-cli [--config <file>] <dbfile>
    // --config names the configuration file the open reads
    // (00-overview.md section 4.2); without it, the open
    // discovers `<dbfile>.conf` next to the database, or falls
    // back to the compiled-in defaults.
    std::string config_path;
    std::string path;
    if (argc == 2) {
        path = argv[1];
    } else if (argc == 4 && std::string_view(argv[1]) == "--config") {
        config_path = argv[2];
        path = argv[3];
    } else {
        std::fprintf(stderr,
                     "usage: jomodb-cli [--config <file>] <dbfile>\n");
        return 1;
    }
    // Db::open creates the database iff the file does not exist
    // (07 section 1), so existence beforehand decides the banner.
    const bool existed = std::filesystem::exists(path);
    Options options;
    options.config_path = config_path;
    auto db = Db::open_with_options(path, options);
    if (!db) {
        std::fprintf(stderr, "jomodb-cli: cannot open '%s': [%s] %s\n",
                     path.c_str(), to_string(db.error().error),
                     error_message(db.error().error));
        return 1;
    }
    std::cout << "JomoDB REPL — opened " << path
              << (existed ? " (recovered)\n" : " (created)\n");
    return Repl(std::move(db).value()).run();
}
