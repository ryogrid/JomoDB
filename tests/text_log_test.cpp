// Text logger tests (design-mvcc/00-overview.md section 5):
// the line format, level filtering, the disabled logger,
// size-based rotation with numbered generations, and
// append-at-open adopting the existing file's size. Plain main()
// + checks, in the style of the other suites. Self-contained
// against src/common/text_log.*.

#include <cstdio>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#include <unistd.h>

#include "common/text_log.hpp"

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

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-text-log-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

// Removes the live file and every generation the tests may have
// produced.
void cleanup(const std::string& base) {
    ::unlink(base.c_str());
    for (int n = 1; n <= 6; ++n) {
        ::unlink((base + "." + std::to_string(n)).c_str());
    }
}

bool exists(const std::string& path) {
    std::error_code ec;
    return std::filesystem::exists(path, ec);
}

std::uint64_t file_size(const std::string& path) {
    std::error_code ec;
    const auto size = std::filesystem::file_size(path, ec);
    return ec ? 0 : size;
}

std::string read_all(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    std::ostringstream out;
    out << in.rdbuf();
    return out.str();
}

std::vector<std::string> lines_of(const std::string& content) {
    std::vector<std::string> lines;
    std::istringstream in(content);
    std::string line;
    while (std::getline(in, line)) lines.push_back(line);
    return lines;
}

// The fixed-shape prefix of a line: a 23-character timestamp
// (YYYY-MM-DDTHH:MM:SS.mmm) followed by a space. Digit positions
// are checked, separators exactly.
bool has_timestamp_prefix(const std::string& line) {
    if (line.size() < 24) return false;
    auto digit = [&](std::size_t i) {
        return line[i] >= '0' && line[i] <= '9';
    };
    for (std::size_t i : {0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17,
                          18, 20, 21, 22}) {
        if (!digit(i)) return false;
    }
    return line[4] == '-' && line[7] == '-' && line[10] == 'T' &&
           line[13] == ':' && line[16] == ':' && line[19] == '.' &&
           line[23] == ' ';
}

TextLogSettings settings_for(const std::string& path) {
    TextLogSettings settings;
    settings.file = path;
    settings.min_level = TextLogLevel::kDebug;  // let everything through
    return settings;
}

void format_and_content() {
    const std::string path = scratch_path("format");
    cleanup(path);
    {
        TextLog log(settings_for(path));
        CHECK(log.enabled());
        log.info("db", "opened jomodb.db (config=jomodb.db.conf)");
        log.info("checkpoint",
                 "done pages_written=41 fpi=7 wal_truncated_to=8388608 "
                 "duration_ms=107");
        log.warn("deadlock", "victim tx=118 aborted (cycle_length=3)");
        log.error("recovery", "meta page unreadable");
    }
    const auto lines = lines_of(read_all(path));
    CHECK(lines.size() == 4);
    if (lines.size() != 4) {
        cleanup(path);
        return;
    }
    for (const auto& line : lines) CHECK(has_timestamp_prefix(line));
    // The level is padded to five characters: INFO and WARN are
    // followed by two spaces before the bracket, ERROR by one.
    CHECK(lines[0].substr(24) ==
          "INFO  [db] opened jomodb.db (config=jomodb.db.conf)");
    CHECK(lines[1].substr(24) ==
          "INFO  [checkpoint] done pages_written=41 fpi=7 "
          "wal_truncated_to=8388608 duration_ms=107");
    CHECK(lines[2].substr(24) ==
          "WARN  [deadlock] victim tx=118 aborted (cycle_length=3)");
    CHECK(lines[3].substr(24) ==
          "ERROR [recovery] meta page unreadable");
    // The file ends with a newline (every line is terminated).
    const std::string content = read_all(path);
    CHECK(!content.empty() && content.back() == '\n');
    cleanup(path);
}

void level_filtering() {
    const std::string path = scratch_path("levels");
    cleanup(path);
    auto settings = settings_for(path);
    settings.min_level = TextLogLevel::kWarn;
    {
        TextLog log(settings);
        log.debug("db", "debug detail");
        log.info("db", "info detail");
        log.warn("db", "warn detail");
        log.error("db", "error detail");
    }
    const auto lines = lines_of(read_all(path));
    CHECK(lines.size() == 2);
    const std::string content = read_all(path);
    CHECK(content.find("warn detail") != std::string::npos);
    CHECK(content.find("error detail") != std::string::npos);
    CHECK(content.find("info detail") == std::string::npos);
    CHECK(content.find("debug detail") == std::string::npos);
    cleanup(path);
}

void disabled_logger_is_noop() {
    TextLogSettings settings;  // file empty: the default
    TextLog log(settings);
    CHECK(!log.enabled());
    // None of these may crash, create a file, or print anything.
    log.error("db", "must not appear anywhere");
    log.info("checkpoint", "must not appear anywhere");
    CHECK(!log.enabled());
}

void level_name_parsing() {
    CHECK(parse_text_log_level("error") == TextLogLevel::kError);
    CHECK(parse_text_log_level("warn") == TextLogLevel::kWarn);
    CHECK(parse_text_log_level("info") == TextLogLevel::kInfo);
    CHECK(parse_text_log_level("debug") == TextLogLevel::kDebug);
    CHECK(parse_text_log_level("INFO") == std::nullopt);
    CHECK(parse_text_log_level("warning") == std::nullopt);
    CHECK(parse_text_log_level("") == std::nullopt);
    CHECK(text_log_level_name(TextLogLevel::kError) == "ERROR");
    CHECK(text_log_level_name(TextLogLevel::kWarn) == "WARN");
    CHECK(text_log_level_name(TextLogLevel::kInfo) == "INFO");
    CHECK(text_log_level_name(TextLogLevel::kDebug) == "DEBUG");
}

void rotation_keeps_generations() {
    const std::string path = scratch_path("rotate");
    cleanup(path);
    auto settings = settings_for(path);
    settings.max_file_bytes = 300;
    settings.max_files = 3;  // live + .1 + .2, nothing older
    constexpr int kLines = 40;
    {
        TextLog log(settings);
        for (int i = 0; i < kLines; ++i) {
            log.info("test", "rotation line " + std::to_string(i) +
                                 " padding-padding");
        }
    }
    // All three files exist, and no fourth generation was kept.
    CHECK(exists(path));
    CHECK(exists(path + ".1"));
    CHECK(exists(path + ".2"));
    CHECK(!exists(path + ".3"));
    // The live file respects the cap: rotation happens before a
    // write that would exceed it, and each single line is smaller
    // than the cap.
    CHECK(file_size(path) <= 300);
    CHECK(file_size(path + ".1") <= 300);
    // The newest line is the last line of the live file, and the
    // oldest lines are gone (fewer lines survive than were
    // written).
    const auto live = lines_of(read_all(path));
    CHECK(!live.empty());
    if (!live.empty()) {
        CHECK(live.back().find("rotation line 39") !=
              std::string::npos);
    }
    std::size_t surviving = live.size();
    surviving += lines_of(read_all(path + ".1")).size();
    surviving += lines_of(read_all(path + ".2")).size();
    CHECK(surviving < kLines);
    CHECK(surviving > 0);
    // Every surviving line is whole (rotation never splits one).
    for (const std::string& gen : {path, path + ".1", path + ".2"}) {
        const std::string content = read_all(gen);
        CHECK(!content.empty() && content.back() == '\n');
        for (const auto& line : lines_of(content)) {
            CHECK(has_timestamp_prefix(line));
            CHECK(line.find("rotation line") != std::string::npos);
        }
    }
    cleanup(path);
}

void single_oversized_line_is_written_whole() {
    const std::string path = scratch_path("oversized");
    cleanup(path);
    auto settings = settings_for(path);
    settings.max_file_bytes = 50;  // smaller than one line
    settings.max_files = 2;
    const std::string big_message(120, 'x');
    {
        TextLog log(settings);
        log.info("test", big_message);
        log.info("test", "second");
    }
    // The oversized line went into the empty file whole; writing
    // the second line rotated it into .1 first.
    CHECK(read_all(path + ".1").find(big_message) !=
          std::string::npos);
    const auto live = lines_of(read_all(path));
    CHECK(live.size() == 1);
    if (live.size() == 1) {
        CHECK(live[0].find("second") != std::string::npos);
    }
    cleanup(path);
}

void append_preserves_existing_content() {
    const std::string path = scratch_path("append");
    cleanup(path);
    {
        std::ofstream out(path, std::ios::binary);
        out << "pre-existing line\n";
    }
    {
        TextLog log(settings_for(path));
        log.info("db", "appended after restart");
    }
    const auto lines = lines_of(read_all(path));
    CHECK(lines.size() == 2);
    if (lines.size() == 2) {
        CHECK(lines[0] == "pre-existing line");
        CHECK(lines[1].find("appended after restart") !=
              std::string::npos);
    }
    cleanup(path);
}

void append_adopts_existing_size() {
    const std::string path = scratch_path("adopt");
    cleanup(path);
    // A pre-existing file of 180 bytes against a 200-byte cap: if
    // the logger adopted the size, the very first new line (well
    // over 20 bytes) rotates the old content into .1 before being
    // written. If it had started accounting from 0, the old
    // content would still be in the live file.
    {
        std::ofstream out(path, std::ios::binary);
        out << std::string(179, 'x') << '\n';
    }
    CHECK(file_size(path) == 180);
    auto settings = settings_for(path);
    settings.max_file_bytes = 200;
    settings.max_files = 2;
    {
        TextLog log(settings);
        log.info("db", "first line after restart");
    }
    CHECK(file_size(path + ".1") == 180);
    const std::string live = read_all(path);
    CHECK(live.find("first line after restart") != std::string::npos);
    CHECK(live.find('x') == std::string::npos);
    cleanup(path);
}

void concurrent_lines_never_interleave() {
    const std::string path = scratch_path("concurrent");
    cleanup(path);
    auto settings = settings_for(path);
    settings.max_file_bytes = 64 * 1024 * 1024;  // no rotation here
    constexpr int kThreads = 4;
    constexpr int kPerThread = 250;
    {
        TextLog log(settings);
        std::vector<std::thread> threads;
        for (int t = 0; t < kThreads; ++t) {
            threads.emplace_back([&log, t] {
                for (int i = 0; i < kPerThread; ++i) {
                    log.info("test", "msg-" + std::to_string(t) + "-" +
                                         std::to_string(i));
                }
            });
        }
        for (auto& thread : threads) thread.join();
    }
    const auto lines = lines_of(read_all(path));
    CHECK(lines.size() == kThreads * kPerThread);
    std::vector<int> per_thread(kThreads, 0);
    for (const auto& line : lines) {
        // An interleaved line would break the prefix shape or
        // contain a second message marker.
        CHECK(has_timestamp_prefix(line));
        const auto pos = line.find("msg-");
        CHECK(pos != std::string::npos);
        CHECK(line.find("msg-", pos + 1) == std::string::npos);
        if (pos != std::string::npos) {
            const int t = line[pos + 4] - '0';
            if (0 <= t && t < kThreads) ++per_thread[t];
        }
    }
    for (int t = 0; t < kThreads; ++t) {
        CHECK(per_thread[t] == kPerThread);
    }
    cleanup(path);
}

}  // namespace

int main() {
    format_and_content();
    level_filtering();
    disabled_logger_is_noop();
    level_name_parsing();
    rotation_keeps_generations();
    single_oversized_line_is_written_whole();
    append_preserves_existing_content();
    append_adopts_existing_size();
    concurrent_lines_never_interleave();
    if (failures == 0) {
        std::printf("text_log_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "text_log_test: %d failure(s)\n", failures);
    return 1;
}
