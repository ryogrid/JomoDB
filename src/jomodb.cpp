// JomoDB library: the public Db handle (07-public-api.md section 1).
// Internal components live in their own translation units under src/.
#include "jomodb/jomodb.hpp"

#include <filesystem>
#include <type_traits>
#include <utility>

#include "db_inner.hpp"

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
    const bool wal_exists = std::filesystem::exists(path + ".wal");
    // Exactly one of the two files exists: an inconsistent state
    // (02 section 1).
    if (db_exists != wal_exists) return std::unexpected(ErrorState{Error::Corrupt});

    // NOTE: when neither file exists this call creates the database.
    // Two processes racing to create the same database are outside
    // the design's scope — JomoDB is a single-process embedded
    // library — so no cross-process creation lock is taken here.
    auto inner = db_exists ? DbInner::open_existing(path, options)
                           : DbInner::create(path, options);
    if (!inner) {
        return std::unexpected(inner.error());
    }
    return Db(std::move(inner).value());
}

std::expected<void, ErrorState> Db::close() const {
    if (!inner_) return std::unexpected(ErrorState{Error::DbClosed});
    return inner_->close();
}

std::expected<void, ErrorState> Db::shutdown() const {
    if (!inner_) return std::unexpected(ErrorState{Error::DbClosed});
    return inner_->shutdown();
}

}  // namespace jomodb
