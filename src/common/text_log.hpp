#pragma once

// Text logger (design-mvcc/00-overview.md section 5): writes the
// human-readable operations log — database open/shutdown, recovery
// summaries, checkpoint and vacuum run summaries, deadlock victims,
// scheduler backoff events.
//
// This is NOT the WAL. The text log plays no part in durability or
// recovery, and nothing ever reads it back. It exists so a person
// operating the database can see what happened, in order, without
// tooling. It is disabled by default: with no file configured the
// logger is a no-op and the library produces no output at all.
//
// Line format (one event per line, fields separated by single
// spaces):
//
//   2026-12-03T08:38:43.311 INFO  [checkpoint] done pages_written=41 duration_ms=107
//
// - Timestamp: local time, ISO 8601 shape with millisecond
//   precision (YYYY-MM-DDTHH:MM:SS.mmm), no timezone suffix.
// - Level: ERROR / WARN / INFO / DEBUG, padded to five characters.
//   Lines below the configured minimum level are not written.
// - Component tag in brackets. The tags in use are: db, recovery,
//   checkpoint, vacuum, wal, deadlock. The tag is a plain string
//   parameter (not an enum) so a new component needs no change
//   here.
// - Message: free text written for a human. Measurements are
//   appended by the caller as key=value pairs so lines stay
//   greppable.
//
// Content rule (design section 5.1): keys and values written
// through the API are never logged by content — at DEBUG they may
// be described by length only. This component cannot enforce that
// rule: it formats exactly the message its caller composed and
// never sees database keys or values itself. Callers are
// responsible for composing messages that honour the rule.
//
// Failure rule (design section 5.2): logging must never take the
// database down. No method of this class reports an error: if the
// file cannot be opened, a write fails, or a rotation fails, the
// problem is reported once on stderr and the logger degrades to
// writing to stderr (or drops lines) instead of failing its
// caller.

#include <cstdint>
#include <cstdio>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>

namespace jomodb {

// Severity of a text log line. The values are ordered: a line is
// written when its level is at most the configured minimum level
// (so kError is always written, kDebug only at the most verbose
// setting).
enum class TextLogLevel {
    kError = 0,
    kWarn = 1,
    kInfo = 2,
    kDebug = 3,
};

// The unpadded level name used in the line format ("ERROR", ...).
std::string_view text_log_level_name(TextLogLevel level);

// Parses a configuration value for the log.level key: "error",
// "warn", "info", or "debug". Returns std::nullopt for anything
// else (the config parser turns that into a startup error).
std::optional<TextLogLevel> parse_text_log_level(std::string_view name);

// Plain settings for TextLog, mirroring the log.* keys of design
// section 4.4. The members carry the same defaults as the shipped
// configuration file, so a default-constructed settings struct is
// the default configuration. This struct is deliberately not the
// Config type: the caller (DbInner) copies the values it parsed
// into here, which keeps this component free of dependencies.
struct TextLogSettings {
    // log.file: path of the text log. Empty (the default) disables
    // the text log entirely. Relative paths are relative to the
    // working directory.
    std::string file;
    // log.level: minimum level written.
    TextLogLevel min_level = TextLogLevel::kInfo;
    // log.max_file_bytes: rotate the text log before it grows past
    // this size.
    std::uint64_t max_file_bytes = 16 * 1024 * 1024;
    // log.max_files: total number of files kept, counting the live
    // file: the live file plus generations file.1 .. file.(n-1).
    int max_files = 5;
    // log.stderr: also mirror every written line to stderr
    // (a development convenience).
    bool mirror_stderr = false;
};

class TextLog {
  public:
    // Opens the configured file for appending (creating it if
    // needed) and adopts the existing file's size for rotation
    // accounting, so restarts do not defeat the size cap. With an
    // empty file path the logger is disabled and does nothing.
    // An open failure is reported on stderr and degrades the
    // logger to stderr output; construction never fails.
    explicit TextLog(TextLogSettings settings);
    TextLog(const TextLog&) = delete;
    TextLog& operator=(const TextLog&) = delete;
    ~TextLog();

    // True when a file path was configured (the logger may still
    // be in its degraded stderr mode if the file could not be
    // opened). False is the disabled, no-op logger.
    bool enabled() const { return file_configured_; }

    // Writes one line if `level` passes the configured filter.
    // `component` is the bracketed tag (db, recovery, checkpoint,
    // vacuum, wal, deadlock); `message` is the free text, with any
    // measurements already appended as key=value pairs. The
    // message must not contain a newline: the format is one event
    // per line. Thread-safe: concurrent lines never interleave.
    void log(TextLogLevel level, std::string_view component,
             std::string_view message);

    // Level-named conveniences over log().
    void error(std::string_view component, std::string_view message) {
        log(TextLogLevel::kError, component, message);
    }
    void warn(std::string_view component, std::string_view message) {
        log(TextLogLevel::kWarn, component, message);
    }
    void info(std::string_view component, std::string_view message) {
        log(TextLogLevel::kInfo, component, message);
    }
    void debug(std::string_view component, std::string_view message) {
        log(TextLogLevel::kDebug, component, message);
    }

  private:
    // The path of rotated generation `n` (the live file is n = 0):
    // file.1, file.2, ...
    std::string generation_path(int n) const;

    // Rotates the generations and starts a fresh live file.
    // Precondition: mutex_ held and stream_ open. On any failure
    // the problem is reported on stderr and the logger is left in
    // a state where logging continues (to the existing file if it
    // is still there, else to stderr); this never throws and never
    // fails the caller.
    void rotate_locked();

    // Writes the composed line to the current sink and flushes it.
    // Precondition: mutex_ held.
    void write_line_locked(const std::string& line);

    const TextLogSettings settings_;
    // Set from settings_.file at construction: the cheap early-out
    // that makes the disabled logger a true no-op (no locking, no
    // composing) on every call.
    const bool file_configured_;

    // Everything below is guarded by mutex_. One mutex serializes
    // composition, rotation, and the write itself, so a line is a
    // single write and lines from concurrent threads never
    // interleave (design section 5.2).
    mutable std::mutex mutex_;
    // The live file, or nullptr when the file could not be opened
    // (degraded mode: lines go to stderr instead). std::FILE is
    // used rather than a stream so each line is one fwrite plus an
    // fflush, with no formatting state in between.
    std::FILE* stream_ = nullptr;
    // Bytes currently in the live file, including the size adopted
    // at open. The rotation decision compares this plus the next
    // line's size against settings_.max_file_bytes.
    std::uint64_t current_size_ = 0;
    // True once the file sink has failed (open, write, or rotation
    // failure): lines go to stderr and no further file operations
    // are attempted. Set at most once, so a broken log target
    // produces one stderr report, not one per line.
    bool file_broken_ = false;
};

}  // namespace jomodb
