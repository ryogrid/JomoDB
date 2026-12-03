// JomoDB library: the public Db handle (07-public-api.md section 1).
// Internal components live in their own translation units under src/.
#include "jomodb/jomodb.hpp"

#include <algorithm>
#include <filesystem>
#include <optional>
#include <type_traits>
#include <utility>

#include "common/config.hpp"
#include "core/db_inner.hpp"

namespace jomodb {

// The handle properties the design promises, checked mechanically
// (09 Phase 4): a refactor that breaks one fails the build. The
// thread-safety contract itself (Db thread-safe, Tx not) is
// documented, not compiler-enforced (07 section 4).
static_assert(!std::is_copy_constructible_v<Tx> &&
              !std::is_copy_assignable_v<Tx> &&
              std::is_move_constructible_v<Tx>,
              "Tx must be move-only");
static_assert(std::is_copy_constructible_v<Db> &&
              std::is_copy_assignable_v<Db>,
              "Db must be a copyable handle");
static_assert(!std::is_copy_constructible_v<PageGuard> &&
              !std::is_copy_assignable_v<PageGuard> &&
              std::is_move_constructible_v<PageGuard>,
              "PageGuard must be move-only");

const char* to_string(Error e) noexcept {
    switch (e) {
        case Error::NotFound: return "NotFound";
        case Error::TxAborted: return "TxAborted";
        case Error::TxNotActive: return "TxNotActive";
        case Error::DbClosed: return "DbClosed";
        case Error::InvalidArgument: return "InvalidArgument";
        case Error::KeyTooLarge: return "KeyTooLarge";
        case Error::ValueTooLarge: return "ValueTooLarge";
        case Error::BufferFull: return "BufferFull";
        case Error::Io: return "Io";
        case Error::Corrupt: return "Corrupt";
    }
    return "Unknown";
}

Db::Db(std::shared_ptr<DbInner> inner) : inner_(std::move(inner)) {}

Db::Db(const Db& other) = default;
Db& Db::operator=(const Db& other) = default;
Db::Db(Db&& other) noexcept = default;
Db& Db::operator=(Db&& other) noexcept = default;
Db::~Db() = default;

std::expected<Db, ErrorState> Db::open(std::string_view filepath) {
    return open_with_options(filepath, Options{});
}

std::expected<Db, ErrorState> Db::open_with_options(std::string_view filepath,
                                 const Options& options) {
    const std::string path(filepath);
    const bool db_exists = std::filesystem::exists(path);
    // The WAL is a set of segment files `<path>.wal.NNNNNNNNNN`
    // (design-mvcc/03 section 5); the pair exists when the DB file
    // and at least one segment do — or neither does (a fresh
    // database). A lone legacy `<path>.wal` file also counts as
    // "WAL exists": a version-1 pair then reaches the meta-page
    // checks in DbInner::open_existing and is rejected there
    // (03 section 6.1) instead of being mistaken for a fresh
    // database and overwritten.
    bool wal_exists = std::filesystem::exists(path + ".wal");
    if (!wal_exists) {
        const std::filesystem::path db_path(path);
        const std::string prefix = db_path.filename().string() + ".wal.";
        std::error_code ec;
        for (const auto& entry : std::filesystem::directory_iterator(
                 db_path.parent_path().empty() ? std::filesystem::path(".")
                                               : db_path.parent_path(),
                 ec)) {
            const std::string name = entry.path().filename().string();
            if (name.size() == prefix.size() + 10 &&
                name.compare(0, prefix.size(), prefix) == 0 &&
                std::all_of(name.begin() + prefix.size(), name.end(),
                            [](char c) { return c >= '0' && c <= '9'; })) {
                wal_exists = true;
                break;
            }
        }
    }
    // Exactly one of the two exists: an inconsistent state
    // (02 section 1).
    if (db_exists != wal_exists) return std::unexpected(ErrorState{Error::Corrupt});

    // Configuration discovery (00 section 4.2): the explicit path
    // from Options when one was given, else the `<db file
    // path>.conf` sibling when it exists, else the compiled-in
    // defaults. A file that is read but does not parse fails the
    // open (00 section 4.1) — before any file is created, so a
    // mistyped configuration never leaves a half-made database.
    // (The loader's file:line message cannot cross this API —
    // ErrorState carries no text — so only its code is reported.)
    auto loaded = internal::load_config_for_database(
        path, options.config_path.empty()
                  ? std::nullopt
                  : std::optional<std::string_view>(options.config_path));
    if (!loaded) {
        return std::unexpected(loaded.error().state);
    }
    // On the public path Options::frame_count takes precedence
    // over the file's frame_count key (00 section 4.3): stamp it
    // into the loaded configuration, which is the only thing
    // DbInner reads.
    loaded.value().config.frame_count = options.frame_count;

    // NOTE: when neither file exists this call creates the database.
    // Two processes racing to create the same database are outside
    // the design's scope — JomoDB is a single-process embedded
    // library — so no cross-process creation lock is taken here.
    auto inner = db_exists ? DbInner::open_existing(path, options,
                                                    loaded.value())
                           : DbInner::create(path, options, loaded.value());
    if (!inner) {
        return std::unexpected(inner.error());
    }
    return Db(std::move(inner).value());
}

std::expected<void, ErrorState> Db::shutdown() const {
    if (!inner_) return std::unexpected(ErrorState{Error::DbClosed});
    return inner_->shutdown();
}

}  // namespace jomodb
