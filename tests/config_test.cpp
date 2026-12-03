// Config file tests (design-mvcc/00-overview.md section 4):
// compiled-in defaults, the `key = value` grammar, open-time
// discovery order, and every error class (unknown / duplicate /
// malformed / wrong-shaped value), including the file:line shape
// of the error messages. Plain main() + checks, standard library
// only. Self-contained against src/common/config.*.

#include <cstdio>
#include <fstream>
#include <string>

#include <unistd.h>

#include "common/config.hpp"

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

using namespace jomodb::internal;

// Field-by-field equality, so a defaults mismatch names the field
// through the failing CHECK line at the call site.
bool same_config(const Config& a, const Config& b) {
    return a.frame_count == b.frame_count &&
           a.storage_max_key_bytes == b.storage_max_key_bytes &&
           a.storage_max_value_bytes == b.storage_max_value_bytes &&
           a.checkpoint_interval_seconds == b.checkpoint_interval_seconds &&
           a.checkpoint_wal_threshold_bytes == b.checkpoint_wal_threshold_bytes &&
           a.wal_segment_size_bytes == b.wal_segment_size_bytes &&
           a.vacuum_interval_seconds == b.vacuum_interval_seconds &&
           a.vacuum_dead_percent_threshold == b.vacuum_dead_percent_threshold &&
           a.vacuum_delete_threshold == b.vacuum_delete_threshold &&
           a.vacuum_max_pages == b.vacuum_max_pages &&
           a.vacuum_max_ms == b.vacuum_max_ms &&
           a.scheduler_backoff_max_seconds == b.scheduler_backoff_max_seconds &&
           a.deadlock_detection_interval_ms == b.deadlock_detection_interval_ms &&
           a.tx_lock_wait_timeout_ms == b.tx_lock_wait_timeout_ms &&
           a.memory_transaction_limit_bytes == b.memory_transaction_limit_bytes &&
           a.log_file == b.log_file && a.log_level == b.log_level &&
           a.log_max_file_bytes == b.log_max_file_bytes &&
           a.log_max_files == b.log_max_files && a.log_stderr == b.log_stderr;
}

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-config-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void write_file(const std::string& path, const std::string& text) {
    std::ofstream out{path, std::ios::binary | std::ios::trunc};
    CHECK(out.is_open());
    out << text;
    out.flush();
    CHECK(out.good());
}

void cleanup(const std::string& path) { ::unlink(path.c_str()); }

bool message_has(const ConfigError& error, const std::string& needle) {
    return error.message.find(needle) != std::string::npos;
}

// A parse of `text` (attributed to a fictitious test.conf) must
// fail as InvalidArgument with `needle` in the message.
void expect_parse_error(const std::string& text, const std::string& needle) {
    auto parsed = parse_config_text(text, "test.conf");
    CHECK(!parsed.has_value());
    if (!parsed) {
        CHECK(parsed.error().state.error == jomodb::Error::InvalidArgument);
        CHECK(message_has(parsed.error(), needle));
    }
}

void defaults() {
    // The struct's default member initializers are the registry
    // defaults of section 4.4.
    const Config config;
    CHECK(config.frame_count == 1024);
    CHECK(config.storage_max_key_bytes == 10'737'418'240);
    CHECK(config.storage_max_value_bytes == 10'737'418'240);
    CHECK(config.checkpoint_interval_seconds == 300);
    CHECK(config.checkpoint_wal_threshold_bytes == 67'108'864);
    CHECK(config.wal_segment_size_bytes == 16'777'216);
    CHECK(config.vacuum_interval_seconds == 600);
    CHECK(config.vacuum_dead_percent_threshold == 20);
    CHECK(config.vacuum_delete_threshold == 10'000);
    CHECK(config.vacuum_max_pages == 64);
    CHECK(config.vacuum_max_ms == 25);
    CHECK(config.scheduler_backoff_max_seconds == 3600);
    CHECK(config.deadlock_detection_interval_ms == 100);
    CHECK(config.tx_lock_wait_timeout_ms == 5000);
    CHECK(config.memory_transaction_limit_bytes == 268'435'456);
    CHECK(config.log_file.empty());
    CHECK(config.log_level == "info");
    CHECK(config.log_max_file_bytes == 16'777'216);
    CHECK(config.log_max_files == 5);
    CHECK(!config.log_stderr);

    // Empty text, and text with only comments and blank lines,
    // both parse to the defaults.
    auto empty = parse_config_text("", "test.conf");
    CHECK(empty.has_value());
    if (empty) CHECK(same_config(*empty, Config{}));
    auto comments = parse_config_text("# nothing here\n\n   \n#x\n", "test.conf");
    CHECK(comments.has_value());
    if (comments) CHECK(same_config(*comments, Config{}));
}

void parsing() {
    auto parsed = parse_config_text(
        "# a comment line\n"
        "frame_count = 2048\n"
        "  checkpoint.interval_seconds   =   0   \n"  // loose spacing
        "checkpoint.wal_threshold_bytes = 1024 # trailing comment\n"
        "storage.max_key_bytes = 4096\n"
        "storage.max_value_bytes = 8192\n"
        "memory.transaction_limit_bytes = 0\n"  // 0 disables the limit
        "tx.lock_wait_timeout_ms = 0\n"
        "log.stderr = true\n"
        "log.file = my logs/server log.txt\n"  // string: spaces kept
        "log.level = debug\n"
        "vacuum.max_ms = 50\r\n",  // CRLF line ending
        "test.conf");
    CHECK(parsed.has_value());
    if (parsed) {
        CHECK(parsed->frame_count == 2048);
        CHECK(parsed->checkpoint_interval_seconds == 0);
        CHECK(parsed->checkpoint_wal_threshold_bytes == 1024);
        CHECK(parsed->storage_max_key_bytes == 4096);
        CHECK(parsed->storage_max_value_bytes == 8192);
        CHECK(parsed->memory_transaction_limit_bytes == 0);
        CHECK(parsed->tx_lock_wait_timeout_ms == 0);
        CHECK(parsed->log_stderr);
        CHECK(parsed->log_file == "my logs/server log.txt");
        CHECK(parsed->log_level == "debug");
        CHECK(parsed->vacuum_max_ms == 50);
        // Keys the text does not set keep their defaults.
        CHECK(parsed->wal_segment_size_bytes == 16'777'216);
        CHECK(parsed->log_max_files == 5);
    }

    // A string value may itself contain '=' (split is on the
    // first one) and a trailing comment is stripped from it.
    auto with_equals = parse_config_text("log.file = a=b.txt # note\n", "test.conf");
    CHECK(with_equals.has_value());
    if (with_equals) CHECK(with_equals->log_file == "a=b.txt");

    // An explicitly empty string value is legal (for log.file it
    // means the text log is off).
    auto empty_string = parse_config_text("log.file =\n", "test.conf");
    CHECK(empty_string.has_value());
    if (empty_string) CHECK(empty_string->log_file.empty());

    // Every registry key at its default value parses to exactly
    // the compiled-in defaults — this is the shape of the shipped
    // jomodb.conf.
    auto all_defaults = parse_config_text(
        "frame_count = 1024\n"
        "storage.max_key_bytes = 10737418240\n"
        "storage.max_value_bytes = 10737418240\n"
        "checkpoint.interval_seconds = 300\n"
        "checkpoint.wal_threshold_bytes = 67108864\n"
        "wal.segment_size_bytes = 16777216\n"
        "vacuum.interval_seconds = 600\n"
        "vacuum.dead_percent_threshold = 20\n"
        "vacuum.delete_threshold = 10000\n"
        "vacuum.max_pages = 64\n"
        "vacuum.max_ms = 25\n"
        "scheduler.backoff_max_seconds = 3600\n"
        "deadlock.detection_interval_ms = 100\n"
        "tx.lock_wait_timeout_ms = 5000\n"
        "memory.transaction_limit_bytes = 268435456\n"
        "log.file =\n"
        "log.level = info\n"
        "log.max_file_bytes = 16777216\n"
        "log.max_files = 5\n"
        "log.stderr = false\n",
        "test.conf");
    CHECK(all_defaults.has_value());
    if (all_defaults) CHECK(same_config(*all_defaults, Config{}));
}

void error_classes() {
    // Unknown key: the message names the file, the line (the bad
    // line is line 3, after a comment and a blank line), and the
    // key — the section 4.1 example shape.
    expect_parse_error("# comment\n\nchekpoint.interval_seconds = 5\n",
                       "test.conf:3: unknown key 'chekpoint.interval_seconds'");
    // Duplicate key, reported at the second occurrence.
    expect_parse_error("frame_count = 1\nframe_count = 2\n",
                       "test.conf:2: duplicate key 'frame_count'");
    // Malformed lines: no '=' at all, and an empty key.
    expect_parse_error("frame_count 1024\n", "test.conf:1: malformed line");
    expect_parse_error("= 1024\n", "test.conf:1: malformed line");
    // Wrong-shaped integers: text, a sign, trailing junk, an empty
    // value, and a boolean word.
    expect_parse_error("frame_count = abc\n", "'frame_count'");
    expect_parse_error("frame_count = -1\n", "'frame_count'");
    expect_parse_error("frame_count = 12x\n", "'frame_count'");
    expect_parse_error("frame_count =\n", "'frame_count'");
    expect_parse_error("log.max_files = true\n", "'log.max_files'");
    // An integer too large for the value type is its own message.
    expect_parse_error("frame_count = 99999999999999999999999999999\n",
                       "out of range");
    // Wrong-shaped boolean.
    expect_parse_error("log.stderr = yes\n", "'log.stderr'");
    // log.level is a string key whose value is an enumeration.
    expect_parse_error("log.level = trace\n", "'log.level'");
    expect_parse_error("log.level =\n", "'log.level'");
}

void discovery() {
    const std::string db_path = scratch_path("disc") + ".db";
    const std::string sibling = db_path + ".conf";
    const std::string explicit_path = scratch_path("explicit") + ".conf";
    cleanup(db_path);
    cleanup(sibling);
    cleanup(explicit_path);

    // Neither an explicit path nor a sibling: compiled-in
    // defaults, and no source to record.
    auto none = load_config_for_database(db_path, std::nullopt);
    CHECK(none.has_value());
    if (none) {
        CHECK(same_config(none->config, Config{}));
        CHECK(none->source.empty());
    }

    // A sibling next to the database file is picked up.
    write_file(sibling, "frame_count = 111\n");
    auto from_sibling = load_config_for_database(db_path, std::nullopt);
    CHECK(from_sibling.has_value());
    if (from_sibling) {
        CHECK(from_sibling->config.frame_count == 111);
        CHECK(from_sibling->source == sibling);
    }

    // An explicit path wins over the sibling.
    write_file(explicit_path, "frame_count = 222\n");
    auto from_explicit = load_config_for_database(db_path, explicit_path);
    CHECK(from_explicit.has_value());
    if (from_explicit) {
        CHECK(from_explicit->config.frame_count == 222);
        CHECK(from_explicit->source == explicit_path);
    }

    // An explicit path that does not exist is an I/O error, never
    // a silent fall back.
    auto missing = load_config_for_database(db_path, scratch_path("no-such.conf"));
    CHECK(!missing.has_value());
    if (!missing) CHECK(missing.error().state.error == jomodb::Error::Io);

    // A sibling that exists but does not parse fails the load
    // (it was put there to be read).
    write_file(sibling, "bogus.key = 1\n");
    auto bad_sibling = load_config_for_database(db_path, std::nullopt);
    CHECK(!bad_sibling.has_value());
    if (!bad_sibling) {
        CHECK(bad_sibling.error().state.error == jomodb::Error::InvalidArgument);
        CHECK(message_has(bad_sibling.error(), "unknown key 'bogus.key'"));
    }

    cleanup(sibling);
    cleanup(explicit_path);
}

void file_loading() {
    const std::string path = scratch_path("file") + ".conf";
    cleanup(path);

    // A missing file is an I/O error carrying the OS error.
    auto missing = parse_config_file(path);
    CHECK(!missing.has_value());
    if (!missing) {
        CHECK(missing.error().state.error == jomodb::Error::Io);
        CHECK(missing.error().state.os_error.value() != 0);
    }

    // A file on disk round-trips through the parser, and parse
    // errors in it name the real path.
    write_file(path, "vacuum.max_pages = 7\nlog.level = warn\n");
    auto parsed = parse_config_file(path);
    CHECK(parsed.has_value());
    if (parsed) {
        CHECK(parsed->vacuum_max_pages == 7);
        CHECK(parsed->log_level == "warn");
    }
    write_file(path, "frame_count = nope\n");
    auto bad = parse_config_file(path);
    CHECK(!bad.has_value());
    if (!bad) CHECK(message_has(bad.error(), path + ":1:"));

    cleanup(path);
}

#ifdef JOMODB_CONF_PATH
void shipped_conf() {
    // The shipped jomodb.conf itself must parse and restate
    // exactly the compiled-in defaults, field by field — the
    // header comment in config.hpp claims the file "only
    // restates" the struct defaults, and this is the check that
    // keeps that true. The inline all-defaults case in parsing()
    // covers the same grammar without the file.
    auto parsed = parse_config_file(JOMODB_CONF_PATH);
    CHECK(parsed.has_value());
    if (parsed) CHECK(same_config(*parsed, Config{}));
}
#endif

}  // namespace

int main() {
    defaults();
    parsing();
    error_classes();
    discovery();
    file_loading();
#ifdef JOMODB_CONF_PATH
    shipped_conf();
#endif

    if (failures != 0) {
        std::fprintf(stderr, "config_test: %d check(s) failed\n", failures);
        return 1;
    }
    std::puts("config_test: all checks passed");
    return 0;
}
