#pragma once

// JomoDB — a simple embedded on-disk key-value store.
//
// The design documents under `jomodb-design/` are the specification.
// Implementation follows the phase plan in
// `jomodb-design/09-implementation-plan.md`; progress is tracked in
// `TODO.md`.
//
// Phase 1 surface: the error taxonomy and `Result` (07-public-api.md
// section 3), and `Db::open` / `Db::close` with the `Options` struct
// (decision D4). The transaction API (`Db::begin`, `Tx`) lands in
// Phase 3.

#include <cassert>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string_view>
#include <system_error>
#include <variant>

namespace jomodb {

inline constexpr int kVersionMajor = 0;
inline constexpr int kVersionMinor = 1;

// API-contract size limits (02-files-and-pages.md section 5).
inline constexpr std::size_t kMaxKeySize = 1024;
inline constexpr std::size_t kMaxValueSize = 1978;

// Default buffer pool size in frames (04-buffer-pool.md section 1).
inline constexpr std::size_t kDefaultFrameCount = 1024;

// The single public error taxonomy (07-public-api.md section 3). Each
// enumerator corresponds to exactly one former return code.
enum class Error {
    NotFound,        // Get/Delete of a non-existent key; transaction continues
    TxAborted,       // No-wait lock conflict: the transaction was rolled back
    TxNotActive,     // The Tx already finished (committed / rolled back / aborted)
    DbClosed,        // The Db is closed
    InvalidArgument, // Empty key, malformed UTF-8, start/end misuse
    KeyTooLarge,     // Key longer than 1,024 bytes
    ValueTooLarge,   // Value longer than the applicable limit
    BufferFull,      // No evictable buffer pool frame; the transaction was rolled back
    Io,              // A file operation failed
    Corrupt,         // Checksum failure / inconsistent files
};

// The enumerator's name without the qualifier ("TxAborted"), for
// logging and for the REPL's bracketed error display.
const char* to_string(Error e) noexcept;

// The error payload carried inside a `Result`: the taxonomy code plus
// the OS error behind `Error::Io` (empty for other codes).
struct ErrorState {
    Error error;
    std::error_code os_error;
};

// A minimal hand-written value-or-error return type modelled on
// `std::expected` (a C++23 feature this design forgoes; decision D11).
// Calling `value()` on an error result, or `error()` on a value
// result, is a contract violation checked by an assertion in debug
// builds.
template <typename T>
class Result {
  public:
    static Result ok(T value) { return Result(std::move(value)); }
    static Result error(Error e, std::error_code ec = {}) {
        return Result(ErrorState{e, ec});
    }

    bool has_value() const noexcept {
        return std::holds_alternative<T>(state_);
    }
    explicit operator bool() const noexcept { return has_value(); }

    T& value() & {
        assert(has_value());
        return std::get<T>(state_);
    }
    const T& value() const& {
        assert(has_value());
        return std::get<T>(state_);
    }
    T&& value() && {
        assert(has_value());
        return std::get<T>(std::move(state_));
    }

    Error error() const noexcept {
        assert(!has_value());
        return std::get<ErrorState>(state_).error;
    }
    // The OS error behind Error::Io (empty for other codes).
    std::error_code error_code() const noexcept {
        assert(!has_value());
        return std::get<ErrorState>(state_).os_error;
    }

  private:
    explicit Result(T value) : state_(std::move(value)) {}
    explicit Result(ErrorState state) : state_(state) {}

    std::variant<T, ErrorState> state_;
};

template <>
class Result<void> {
  public:
    static Result ok() { return Result(); }
    static Result error(Error e, std::error_code ec = {}) {
        return Result(ErrorState{e, ec});
    }

    bool has_value() const noexcept { return !state_.has_value(); }
    explicit operator bool() const noexcept { return has_value(); }

    Error error() const noexcept {
        assert(!has_value());
        return state_->error;
    }
    std::error_code error_code() const noexcept {
        assert(!has_value());
        return state_->os_error;
    }

  private:
    Result() = default;
    explicit Result(ErrorState state) : state_(state) {}

    std::optional<ErrorState> state_;
};

// Open-time options (decision D4, option (b) shape). A plain struct
// with default member initializers; `Db::open` uses the defaults.
struct Options {
    std::size_t frame_count = kDefaultFrameCount;
};

struct DbInner;

// The database handle: a small copyable handle over shared internal
// state (decision D12). All member functions are const and
// thread-safe (07-public-api.md section 4).
class Db {
  public:
    static Result<Db> open(std::string_view filepath);
    static Result<Db> open_with_options(std::string_view filepath,
                                        const Options& options);

    Db(const Db& other);
    Db& operator=(const Db& other);
    Db(Db&& other) noexcept;
    Db& operator=(Db&& other) noexcept;
    ~Db();

    // Flush and close the database (decision D3). Idempotent: calling
    // it twice returns success.
    Result<void> close() const;

  private:
    explicit Db(std::shared_ptr<DbInner> inner);

    std::shared_ptr<DbInner> inner_;
};

}  // namespace jomodb
