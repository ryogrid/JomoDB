#pragma once

// Config: the library's configuration, read from a configuration
// file at open time (design-mvcc/00-overview.md section 4).
//
// The file format is deliberately minimal (section 4.1): one
// `key = value` setting per line, `#` comments, dotted lowercase
// key names, no sections and no quoting. Values are non-negative
// decimal integers (the unit lives in the key name: `_seconds`,
// `_ms`, `_bytes`), `true` / `false`, or a literal string.
// Comment stripping is uniform and happens before parsing: a
// `#` starts a comment anywhere on a line, including inside a
// string value, so string values cannot contain `#`.
//
// Strictness is a feature (section 4.1, OD-2): an unknown key, a
// duplicate key, a malformed line, or a value of the wrong shape
// is a startup error whose message names the file and the line,
// and the open fails. Silently ignoring a mistyped key would
// leave the operator believing a setting took effect when it did
// not.
//
// Discovery (section 4.2): an explicit path handed to the internal
// open entry point wins; otherwise the file `<db file path>.conf`
// next to the database file is used when it exists; otherwise the
// compiled-in defaults below apply. The defaults in this struct
// are the single source of truth — the shipped `jomodb.conf`
// only restates them.

#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>

#include "jomodb/jomodb.hpp"

namespace jomodb::internal {

// A plain struct with default member initializers, in the same
// shape as the public `Options` struct: default-constructing a
// Config yields the compiled-in defaults of section 4.4, and
// parsing a file starts from the defaults and overrides the keys
// the file sets. Member names are the key names with the dots
// replaced by underscores.
struct Config {
    // Buffer pool frames (4 MiB at the default). Mirrors
    // `Options::frame_count`; on the public open path `Options`
    // takes precedence over this value (section 4.3).
    std::uint64_t frame_count = 1024;

    // Maximum size of a key, in bytes. The public header's
    // `kMaxKeySize` is the compiled-in default this value
    // overrides at open (section 1). A key too large for a leaf
    // cell is held in overflow storage (06-overflow-storage.md).
    std::uint64_t storage_max_key_bytes = 10'737'418'240;  // 10 GB
    // Maximum size of a value, in bytes. The public header's
    // `kMaxValueSize` is the compiled-in default this value
    // overrides at open (section 1). A value too large for a leaf
    // cell is held in overflow storage (06-overflow-storage.md).
    std::uint64_t storage_max_value_bytes = 10'737'418'240;  // 10 GB

    // Scheduler time trigger for checkpoints, in seconds.
    // 0 disables the time trigger.
    std::uint64_t checkpoint_interval_seconds = 300;
    // Scheduler workload trigger for checkpoints: run one once
    // this many WAL bytes have been appended since the last
    // completed checkpoint. 0 disables the workload trigger.
    std::uint64_t checkpoint_wal_threshold_bytes = 67'108'864;  // 64 MiB

    // Size of one WAL segment file (03 section 5.2). Creation-time
    // only: an existing database keeps the segment size recorded
    // in its meta page, and this value is then ignored.
    std::uint64_t wal_segment_size_bytes = 16'777'216;  // 16 MiB

    // Scheduler time trigger for vacuum, in seconds. 0 disables
    // the time trigger.
    std::uint64_t vacuum_interval_seconds = 600;
    // Scheduler workload trigger for vacuum: run it when the
    // estimated dead-version share of versioned entries reaches
    // this percent. 0 disables the workload trigger.
    std::uint64_t vacuum_dead_percent_threshold = 20;
    // Scheduler workload trigger for vacuum: run it once this
    // many committed deletes have accumulated since the last
    // vacuum round (05 section 6). 0 disables this trigger.
    std::uint64_t vacuum_delete_threshold = 10'000;
    // Vacuum work quantum: maximum number of pages one vacuum
    // round rewrites (05 section 6).
    std::uint64_t vacuum_max_pages = 64;
    // Vacuum work quantum: maximum duration of one vacuum round,
    // in milliseconds (05 section 6).
    std::uint64_t vacuum_max_ms = 25;

    // Cap for the scheduler's idle/failure backoff (section 6.3).
    std::uint64_t scheduler_backoff_max_seconds = 3600;

    // Period of the deadlock-sweep task (02-deadlock-detection.md).
    std::uint64_t deadlock_detection_interval_ms = 100;
    // Maximum time a lock request waits before its transaction is
    // aborted with a timeout. 0 means wait indefinitely (deadlock
    // detection still applies).
    std::uint64_t tx_lock_wait_timeout_ms = 5000;

    // Soft limit on the total memory charged to all live
    // transactions' staged writes and working state
    // (07-memory-limit-and-spill.md). Oversized staged payloads
    // spill to a per-transaction spill file instead of failing.
    // 0 disables the limit.
    std::uint64_t memory_transaction_limit_bytes = 268'435'456;  // 256 MiB

    // Path of the text log (section 5). Empty — the default —
    // disables the text log entirely. Relative paths are relative
    // to the working directory.
    std::string log_file;
    // Minimum level written to the text log: one of `error`,
    // `warn`, `info`, `debug`. Validated at parse time; any other
    // value is a startup error, like any other wrong-shaped value.
    std::string log_level = "info";
    // Rotate the text log before it grows past this size.
    std::uint64_t log_max_file_bytes = 16'777'216;  // 16 MiB
    // Number of rotated generations kept (`log.file.1` …
    // `log.file.4` plus the live file at the default).
    // Note: `TextLogSettings::max_files` is an `int`, so the
    // DbInner wiring that copies this value across must clamp it
    // to the `int` range rather than narrow it silently.
    std::uint64_t log_max_files = 5;
    // Also mirror every written text-log line to stderr
    // (development convenience).
    bool log_stderr = false;
};

// Why a configuration load failed. The public taxonomy carries no
// message text (`ErrorState` is a code plus an OS error), but
// section 4.1 requires parse errors to name the file and the
// line, so the config loader pairs the `ErrorState` the open will
// report with a human-readable message:
//
//   jomodb.db.conf:14: unknown key 'chekpoint.interval_seconds'
//
// `message` is empty only when the code says everything (never
// for the errors produced today; the field exists so a caller can
// always fall back to the code alone).
struct ConfigError {
    ErrorState state;
    std::string message;
};

// The result of open-time discovery: the effective configuration
// plus where it came from. `source` is the path of the file that
// was read, or empty when the compiled-in defaults were used; the
// text log records it at open (section 5.3).
struct LoadedConfig {
    Config config;
    std::string source;
};

// Parses configuration text. `source_name` is used only in error
// messages (normally the file the text came from). Pure: touches
// no files, so tests exercise the whole grammar through this.
std::expected<Config, ConfigError> parse_config_text(std::string_view text,
                                                     std::string_view source_name);

// Reads and parses one configuration file. A file that cannot be
// opened or read fails with `Error::Io` (and the OS error behind
// it); a file that reads but does not parse fails with
// `Error::InvalidArgument` and the file:line message.
std::expected<Config, ConfigError> parse_config_file(std::string_view path);

// Open-time discovery (section 4.2), in order:
//   1. `explicit_path`, when the host passes one through the
//      internal open entry point. A named file that cannot be
//      read is an error — an explicit choice is never silently
//      ignored.
//   2. The file `<db file path>.conf` next to the database file,
//      when it exists.
//   3. The compiled-in defaults.
std::expected<LoadedConfig, ConfigError> load_config_for_database(
    std::string_view db_file_path, std::optional<std::string_view> explicit_path);

}  // namespace jomodb::internal
