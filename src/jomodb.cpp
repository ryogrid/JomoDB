// JomoDB library: the public Db handle (07-public-api.md section 1).
// Internal components live in their own translation units under src/.
#include "jomodb/jomodb.hpp"

#include <filesystem>
#include <utility>

#include "db_inner.hpp"

namespace jomodb {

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

Result<Db> Db::open(std::string_view filepath) {
    return open_with_options(filepath, Options{});
}

Result<Db> Db::open_with_options(std::string_view filepath,
                                 const Options& options) {
    const std::string path(filepath);
    const bool db_exists = std::filesystem::exists(path);
    const bool wal_exists = std::filesystem::exists(path + ".wal");
    // Exactly one of the two files exists: an inconsistent state
    // (02 section 1).
    if (db_exists != wal_exists) return Result<Db>::error(Error::Corrupt);

    // NOTE: when neither file exists this call creates the database.
    // Two processes racing to create the same database are outside
    // the design's scope — JomoDB is a single-process embedded
    // library — so no cross-process creation lock is taken here.
    auto inner = db_exists ? DbInner::open_existing(path, options)
                           : DbInner::create(path, options);
    if (!inner) {
        return Result<Db>::error(inner.error(), inner.error_code());
    }
    return Result<Db>::ok(Db(std::move(inner).value()));
}

Result<void> Db::close() const {
    if (!inner_) return Result<void>::error(Error::DbClosed);
    return inner_->close();
}

}  // namespace jomodb
