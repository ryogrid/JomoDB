// Config file parsing and open-time discovery
// (design-mvcc/00-overview.md section 4). See config.hpp for the
// format, the strictness rationale, and the discovery order.

#include "common/config.hpp"

#include <cerrno>
#include <charconv>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <system_error>
#include <unordered_set>
#include <utility>

namespace jomodb::internal {
namespace {

// ---------------------------------------------------------------------------
// Small text helpers
// ---------------------------------------------------------------------------

// The format's whitespace: the ASCII spacing characters. (Not
// std::isspace — that one is locale-dependent, and a configuration
// file must parse the same way everywhere.)
bool is_space(char c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\f' || c == '\v';
}

std::string_view trim(std::string_view text) {
    while (!text.empty() && is_space(text.front())) text.remove_prefix(1);
    while (!text.empty() && is_space(text.back())) text.remove_suffix(1);
    return text;
}

// Builds a parse error in the shape section 4.1 mandates:
// "<file>:<line>: <what is wrong>". Parse problems are
// Error::InvalidArgument — the file was read fine; its contents
// are what is wrong.
ConfigError parse_error(std::string_view source, std::size_t line, std::string detail) {
    return ConfigError{ErrorState{Error::InvalidArgument},
                       std::string(source) + ":" + std::to_string(line) + ": " +
                           std::move(detail)};
}

// Builds an I/O error for a file that could not be opened or
// read. `err` is the errno captured at the point of failure (0
// when the stream did not record one).
ConfigError io_error(std::string_view path, int err) {
    const std::error_code code =
        err != 0 ? std::error_code(err, std::generic_category())
                 : std::make_error_code(std::io_errc::stream);
    return ConfigError{ErrorState{Error::Io, code}, std::string(path)};
}

// ---------------------------------------------------------------------------
// The key registry (section 4.4)
// ---------------------------------------------------------------------------
//
// The parser is table-driven: each known key names the Config
// member it sets, so the grammar and the struct cannot drift
// apart — a key that is in no table is an unknown key, full stop.
// Adding a key is one registry row plus one struct member.

struct IntSetting {
    std::string_view key;
    std::uint64_t Config::* field;
};

struct StringSetting {
    std::string_view key;
    std::string Config::* field;
};

struct BoolSetting {
    std::string_view key;
    bool Config::* field;
};

constexpr IntSetting kIntSettings[] = {
    {"frame_count", &Config::frame_count},
    {"storage.max_key_bytes", &Config::storage_max_key_bytes},
    {"storage.max_value_bytes", &Config::storage_max_value_bytes},
    {"checkpoint.interval_seconds", &Config::checkpoint_interval_seconds},
    {"checkpoint.wal_threshold_bytes", &Config::checkpoint_wal_threshold_bytes},
    {"wal.segment_size_bytes", &Config::wal_segment_size_bytes},
    {"vacuum.interval_seconds", &Config::vacuum_interval_seconds},
    {"vacuum.dead_percent_threshold", &Config::vacuum_dead_percent_threshold},
    {"vacuum.delete_threshold", &Config::vacuum_delete_threshold},
    {"vacuum.max_pages", &Config::vacuum_max_pages},
    {"vacuum.max_ms", &Config::vacuum_max_ms},
    {"scheduler.backoff_max_seconds", &Config::scheduler_backoff_max_seconds},
    {"deadlock.detection_interval_ms", &Config::deadlock_detection_interval_ms},
    {"tx.lock_wait_timeout_ms", &Config::tx_lock_wait_timeout_ms},
    {"memory.transaction_limit_bytes", &Config::memory_transaction_limit_bytes},
    {"log.max_file_bytes", &Config::log_max_file_bytes},
    {"log.max_files", &Config::log_max_files},
};

constexpr StringSetting kStringSettings[] = {
    {"log.file", &Config::log_file},
    {"log.level", &Config::log_level},
};

constexpr BoolSetting kBoolSettings[] = {
    {"log.stderr", &Config::log_stderr},
};

template <typename Setting>
const Setting* find_setting(const Setting* table, std::size_t count,
                            std::string_view key) {
    for (std::size_t i = 0; i < count; ++i) {
        if (table[i].key == key) return &table[i];
    }
    return nullptr;
}

// ---------------------------------------------------------------------------
// Value parsing and assignment
// ---------------------------------------------------------------------------

// Parses a non-negative decimal integer. The whole value must be
// digits — no sign, no suffix, no embedded spaces (the unit is in
// the key name, section 4.1). std::from_chars on an unsigned type
// accepts exactly that shape; it reports a leading '-' or '+' as
// invalid, which is what we want.
std::expected<std::uint64_t, ConfigError> parse_integer(std::string_view value,
                                                        std::string_view key,
                                                        std::string_view source,
                                                        std::size_t line) {
    std::uint64_t result = 0;
    const char* const first = value.data();
    const char* const last = first + value.size();
    const auto parsed = std::from_chars(first, last, result);
    if (parsed.ec == std::errc::result_out_of_range) {
        return std::unexpected(parse_error(
            source, line,
            "value '" + std::string(value) + "' for key '" + std::string(key) +
                "' is out of range"));
    }
    if (parsed.ec != std::errc() || parsed.ptr != last) {
        return std::unexpected(parse_error(
            source, line,
            "invalid value '" + std::string(value) + "' for key '" +
                std::string(key) + "' (expected a non-negative integer)"));
    }
    return result;
}

// The only legal values of `log.level` (section 4.4). Checked when
// the key is assigned so the error names the line that set it.
bool is_valid_log_level(std::string_view value) {
    return value == "error" || value == "warn" || value == "info" ||
           value == "debug";
}

// Applies one `key = value` pair to `config`. `value` is already
// trimmed and comment-free.
std::expected<void, ConfigError> apply_setting(Config& config, std::string_view key,
                                               std::string_view value,
                                               std::string_view source,
                                               std::size_t line) {
    if (const IntSetting* setting =
            find_setting(kIntSettings, std::size(kIntSettings), key)) {
        auto parsed = parse_integer(value, key, source, line);
        if (!parsed) return std::unexpected(parsed.error());
        config.*(setting->field) = *parsed;
        return {};
    }
    if (const StringSetting* setting =
            find_setting(kStringSettings, std::size(kStringSettings), key)) {
        // A string value is the rest of the line, taken literally
        // (section 4.1): no quoting, no escapes. It may be empty —
        // for `log.file` empty is meaningful (the log is off).
        if (key == "log.level" && !is_valid_log_level(value)) {
            return std::unexpected(parse_error(
                source, line,
                "invalid value '" + std::string(value) +
                    "' for key 'log.level' (expected one of: error, warn, "
                    "info, debug)"));
        }
        config.*(setting->field) = std::string(value);
        return {};
    }
    if (const BoolSetting* setting =
            find_setting(kBoolSettings, std::size(kBoolSettings), key)) {
        if (value == "true") {
            config.*(setting->field) = true;
            return {};
        }
        if (value == "false") {
            config.*(setting->field) = false;
            return {};
        }
        return std::unexpected(parse_error(
            source, line,
            "invalid value '" + std::string(value) + "' for key '" +
                std::string(key) + "' (expected 'true' or 'false')"));
    }
    return std::unexpected(parse_error(source, line,
                                       "unknown key '" + std::string(key) + "'"));
}

}  // namespace

std::expected<Config, ConfigError> parse_config_text(std::string_view text,
                                                     std::string_view source_name) {
    Config config;  // starts from the compiled-in defaults
    // Keys already seen, for the duplicate check. The views point
    // into `text`, which outlives the parse.
    std::unordered_set<std::string_view> seen;

    // Walk the text line by line. `start` is the offset of the
    // current line and `line_number` its 1-based number, for error
    // messages.
    std::size_t start = 0;
    std::size_t line_number = 0;
    while (true) {
        const std::size_t newline = text.find('\n', start);
        const bool last_line = newline == std::string_view::npos;
        const std::string_view raw_line =
            last_line ? text.substr(start) : text.substr(start, newline - start);
        ++line_number;

        // `#` starts a comment that runs to the end of the line
        // (section 4.1) — for every line, string values included,
        // so stripping it first keeps one uniform rule.
        const std::string_view line = trim(raw_line.substr(0, raw_line.find('#')));
        if (!line.empty()) {
            // A setting is a single split on the first `=`.
            const std::size_t equals = line.find('=');
            if (equals == std::string_view::npos) {
                return std::unexpected(parse_error(
                    source_name, line_number, "malformed line (expected 'key = value')"));
            }
            const std::string_view key = trim(line.substr(0, equals));
            const std::string_view value = trim(line.substr(equals + 1));
            if (key.empty()) {
                return std::unexpected(parse_error(
                    source_name, line_number, "malformed line (expected 'key = value')"));
            }
            if (!seen.insert(key).second) {
                return std::unexpected(parse_error(
                    source_name, line_number,
                    "duplicate key '" + std::string(key) + "'"));
            }
            auto applied = apply_setting(config, key, value, source_name, line_number);
            if (!applied) return std::unexpected(applied.error());
        }

        if (last_line) break;
        start = newline + 1;
        if (start == text.size()) break;  // trailing newline: no further line
    }
    return config;
}

std::expected<Config, ConfigError> parse_config_file(std::string_view path) {
    std::ifstream input{std::string(path), std::ios::binary};
    if (!input) return std::unexpected(io_error(path, errno));
    const std::string text{std::istreambuf_iterator<char>(input),
                           std::istreambuf_iterator<char>()};
    if (input.bad()) return std::unexpected(io_error(path, errno));
    return parse_config_text(text, path);
}

std::expected<LoadedConfig, ConfigError> load_config_for_database(
    std::string_view db_file_path, std::optional<std::string_view> explicit_path) {
    // (1) An explicit path from the internal open entry point.
    if (explicit_path.has_value()) {
        auto parsed = parse_config_file(*explicit_path);
        if (!parsed) return std::unexpected(parsed.error());
        return LoadedConfig{*parsed, std::string(*explicit_path)};
    }
    // (2) `<db file path>.conf` next to the database file, when it
    // exists. A sibling that exists but does not parse is an
    // error, not a silent fall back to defaults: the operator put
    // it there to be read.
    const std::string sibling = std::string(db_file_path) + ".conf";
    std::error_code ec;
    if (std::filesystem::exists(sibling, ec)) {
        auto parsed = parse_config_file(sibling);
        if (!parsed) return std::unexpected(parsed.error());
        return LoadedConfig{*parsed, sibling};
    }
    // (3) The compiled-in defaults.
    return LoadedConfig{Config{}, std::string()};
}

}  // namespace jomodb::internal
