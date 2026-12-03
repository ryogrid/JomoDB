// Text logger implementation (design-mvcc/00-overview.md
// section 5). See text_log.hpp for the format and the rules this
// code implements. Only the standard library is used: stdio for
// the file itself (one fwrite + fflush per line) and
// std::filesystem for the size/rename/remove operations of
// rotation.

#include "common/text_log.hpp"

#include <array>
#include <chrono>
#include <ctime>
#include <filesystem>
#include <system_error>
#include <utility>

namespace jomodb {

std::string_view text_log_level_name(TextLogLevel level) {
    switch (level) {
        case TextLogLevel::kError: return "ERROR";
        case TextLogLevel::kWarn: return "WARN";
        case TextLogLevel::kInfo: return "INFO";
        case TextLogLevel::kDebug: return "DEBUG";
    }
    return "INFO";  // unreachable: the switch covers every value
}

std::optional<TextLogLevel> parse_text_log_level(std::string_view name) {
    if (name == "error") return TextLogLevel::kError;
    if (name == "warn") return TextLogLevel::kWarn;
    if (name == "info") return TextLogLevel::kInfo;
    if (name == "debug") return TextLogLevel::kDebug;
    return std::nullopt;
}

namespace {

// Formats `now` as local time with millisecond precision:
// YYYY-MM-DDTHH:MM:SS.mmm (design section 5.1; no timezone suffix
// — the file is read on the machine that wrote it). localtime_r
// is the thread-safe POSIX conversion; this project is POSIX-only
// by design decision D2, and the logger's mutex would not protect
// a plain std::localtime call against other threads in the host
// process using it too.
std::string format_timestamp(std::chrono::system_clock::time_point now) {
    const auto total_ms =
        std::chrono::duration_cast<std::chrono::milliseconds>(
            now.time_since_epoch())
            .count();
    // Split the millisecond count rather than asking the clock for
    // seconds and milliseconds separately, so the two parts always
    // describe the same instant.
    const auto seconds = static_cast<std::time_t>(total_ms / 1000);
    const int millis = static_cast<int>(total_ms % 1000);
    std::tm local{};
    ::localtime_r(&seconds, &local);
    std::array<char, 32> buffer{};
    std::snprintf(buffer.data(), buffer.size(),
                  "%04d-%02d-%02dT%02d:%02d:%02d.%03d",
                  local.tm_year + 1900, local.tm_mon + 1, local.tm_mday,
                  local.tm_hour, local.tm_min, local.tm_sec, millis);
    return buffer.data();
}

// The size of the file at `path`, or 0 when it does not exist (or
// cannot be stat'ed — rotation accounting then starts from 0,
// which only ever rotates earlier than strictly needed).
std::uint64_t file_size_or_zero(const std::string& path) {
    std::error_code ec;
    const auto size = std::filesystem::file_size(path, ec);
    return ec ? 0 : size;
}

}  // namespace

TextLog::TextLog(TextLogSettings settings)
    : settings_(std::move(settings)),
      file_configured_(!settings_.file.empty()) {
    if (!file_configured_) return;  // disabled: no file, no output
    // Append, never truncate, and adopt the existing size so a
    // restart does not defeat the size cap (design section 5.2).
    current_size_ = file_size_or_zero(settings_.file);
    stream_ = std::fopen(settings_.file.c_str(), "a");
    if (stream_ == nullptr) {
        // Degrade to stderr rather than failing the open of the
        // database over a diagnostic file.
        file_broken_ = true;
        std::fprintf(stderr,
                     "jomodb: cannot open text log '%s'; "
                     "logging to stderr instead\n",
                     settings_.file.c_str());
    }
}

TextLog::~TextLog() {
    if (stream_ != nullptr) {
        std::fflush(stream_);
        std::fclose(stream_);
    }
}

std::string TextLog::generation_path(int n) const {
    return settings_.file + "." + std::to_string(n);
}

void TextLog::log(TextLogLevel level, std::string_view component,
                  std::string_view message) {
    // The disabled logger and filtered-out lines return before any
    // locking or composing: both checks read only construction-time
    // state, so they need no synchronization.
    if (!file_configured_) return;
    if (level > settings_.min_level) return;

    const std::lock_guard lock(mutex_);
    // Compose the whole line in memory first; it is then written
    // with a single fwrite under the mutex, so lines from
    // concurrent threads never interleave.
    std::string line = format_timestamp(std::chrono::system_clock::now());
    line += ' ';
    line += text_log_level_name(level);
    // Pad the level to five characters ("INFO " + the separating
    // space reads as two spaces before the bracket, as in the
    // design's examples).
    line.append(5 - text_log_level_name(level).size(), ' ');
    line += " [";
    line += component;
    line += "] ";
    line += message;
    line += '\n';

    // Rotate before writing a line that would grow a non-empty
    // file past the cap. An empty file always takes the line, so a
    // single line larger than the cap is written whole into a
    // fresh file rather than split or dropped.
    if (stream_ != nullptr && current_size_ > 0 &&
        current_size_ + line.size() > settings_.max_file_bytes) {
        rotate_locked();
    }
    write_line_locked(line);
}

void TextLog::rotate_locked() {
    std::fclose(stream_);
    stream_ = nullptr;

    // Shift the generations up by one, oldest first out: delete
    // file.(max_files-1), rename file.(n) to file.(n+1), and
    // finally the live file to file.1. With max_files <= 1 there
    // are no generations to keep, so rotation is just deleting
    // the live file. Renames of generations that do not exist yet
    // (a young log) are expected and not errors.
    std::error_code ec;
    std::string failed_step;
    if (settings_.max_files <= 1) {
        std::filesystem::remove(settings_.file, ec);
        if (ec) failed_step = "remove the live file";
    } else {
        std::filesystem::remove(generation_path(settings_.max_files - 1),
                                ec);
        if (ec) failed_step = "remove the oldest generation";
        for (int n = settings_.max_files - 2; n >= 1 && !ec; --n) {
            if (std::filesystem::exists(generation_path(n))) {
                std::filesystem::rename(generation_path(n),
                                        generation_path(n + 1), ec);
                if (ec) failed_step = "rename a generation";
            }
        }
        if (!ec) {
            std::filesystem::rename(settings_.file, generation_path(1),
                                    ec);
            if (ec) failed_step = "rename the live file";
        }
    }

    // Reopen the live file. If a rename failed, the old live file
    // may still be at the path; appending then continues into it,
    // which is exactly the design's "logging continues to the
    // existing file". The size is re-adopted from the file system
    // either way, so the accounting matches whatever is on disk.
    stream_ = std::fopen(settings_.file.c_str(), "a");
    if (stream_ == nullptr) {
        file_broken_ = true;
        std::fprintf(stderr,
                     "jomodb: cannot reopen text log '%s' after "
                     "rotation; logging to stderr instead\n",
                     settings_.file.c_str());
        return;
    }
    current_size_ = file_size_or_zero(settings_.file);
    if (!failed_step.empty()) {
        std::fprintf(stderr,
                     "jomodb: text log rotation of '%s' failed (%s: "
                     "%s); continuing in the existing file\n",
                     settings_.file.c_str(), failed_step.c_str(),
                     ec.message().c_str());
    }
}

void TextLog::write_line_locked(const std::string& line) {
    if (stream_ != nullptr) {
        // One fwrite for the whole line, flushed immediately: the
        // volume is low (lifecycle events and task summaries), and
        // a crash never loses the most recent lines.
        const bool written =
            std::fwrite(line.data(), 1, line.size(), stream_) ==
                line.size() &&
            std::fflush(stream_) == 0;
        if (!written) {
            // The file sink is broken (disk full, removed target,
            // ...). Report once, degrade to stderr, and never fail
            // the caller — the database must not go down over its
            // diagnostic log.
            std::fclose(stream_);
            stream_ = nullptr;
            file_broken_ = true;
            std::fprintf(stderr,
                         "jomodb: writing the text log '%s' failed; "
                         "logging to stderr instead\n",
                         settings_.file.c_str());
            std::fwrite(line.data(), 1, line.size(), stderr);
            std::fflush(stderr);
            return;
        }
        current_size_ += line.size();
        if (settings_.mirror_stderr) {
            std::fwrite(line.data(), 1, line.size(), stderr);
            std::fflush(stderr);
        }
        return;
    }
    // Degraded mode (the file could not be opened): the line goes
    // to stderr so the events are not silently lost.
    std::fwrite(line.data(), 1, line.size(), stderr);
    std::fflush(stderr);
}

}  // namespace jomodb
