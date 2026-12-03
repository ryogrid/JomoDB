#include "wal/log_record.hpp"

#include <cstring>

#include "common/crc32c.hpp"

namespace jomodb {
namespace {

void put_u16(std::vector<std::byte>& out, std::uint16_t v) {
    out.push_back(static_cast<std::byte>(v & 0xFF));
    out.push_back(static_cast<std::byte>((v >> 8) & 0xFF));
}

void put_u32(std::vector<std::byte>& out, std::uint32_t v) {
    put_u16(out, static_cast<std::uint16_t>(v & 0xFFFF));
    put_u16(out, static_cast<std::uint16_t>((v >> 16) & 0xFFFF));
}

void put_u64(std::vector<std::byte>& out, std::uint64_t v) {
    put_u32(out, static_cast<std::uint32_t>(v & 0xFFFF'FFFFu));
    put_u32(out, static_cast<std::uint32_t>((v >> 32) & 0xFFFF'FFFFu));
}

void put_bytes(std::vector<std::byte>& out, std::span<const std::byte> data) {
    out.insert(out.end(), data.begin(), data.end());
}

std::uint16_t load_u16(std::span<const std::byte> in, std::size_t off) {
    return static_cast<std::uint16_t>(
        std::to_integer<unsigned>(in[off]) |
        (std::to_integer<unsigned>(in[off + 1]) << 8));
}

std::uint32_t load_u32(std::span<const std::byte> in, std::size_t off) {
    return static_cast<std::uint32_t>(load_u16(in, off)) |
           (static_cast<std::uint32_t>(load_u16(in, off + 2)) << 16);
}

std::uint64_t load_u64(std::span<const std::byte> in, std::size_t off) {
    return static_cast<std::uint64_t>(load_u32(in, off)) |
           (static_cast<std::uint64_t>(load_u32(in, off + 4)) << 32);
}

// Bounds-checked reader over the record body; any overrun is a
// structural defect (Error::Corrupt at the decode call site).
struct Reader {
    std::span<const std::byte> bytes;
    std::size_t pos = 0;

    bool u8(std::uint8_t& out) {
        if (pos + 1 > bytes.size()) return false;
        out = std::to_integer<std::uint8_t>(bytes[pos]);
        pos += 1;
        return true;
    }
    bool u16(std::uint16_t& out) {
        if (pos + 2 > bytes.size()) return false;
        out = load_u16(bytes, pos);
        pos += 2;
        return true;
    }
    bool u64(std::uint64_t& out) {
        if (pos + 8 > bytes.size()) return false;
        out = load_u64(bytes, pos);
        pos += 8;
        return true;
    }
    bool take(std::size_t n, std::vector<std::byte>& out) {
        if (pos + n > bytes.size()) return false;
        out.assign(bytes.begin() + static_cast<std::ptrdiff_t>(pos),
                   bytes.begin() + static_cast<std::ptrdiff_t>(pos + n));
        pos += n;
        return true;
    }
    bool done() const { return pos == bytes.size(); }
};

// One optional value image: kind byte 0 = absent, 1 = present and
// followed by a u16 length and the bytes.
bool read_image(Reader& reader,
                std::optional<std::vector<std::byte>>& out) {
    std::uint8_t kind = 0;
    if (!reader.u8(kind)) return false;
    if (kind == 0) {
        out = std::nullopt;
        return true;
    }
    if (kind != 1) return false;
    std::uint16_t length = 0;
    if (!reader.u16(length)) return false;
    std::vector<std::byte> value;
    if (!reader.take(length, value)) return false;
    out = std::move(value);
    return true;
}

}  // namespace

std::vector<std::byte> encode_log_record(const LogRecord& record) {
    std::vector<std::byte> out;
    out.reserve(kLogRecordMinSize + record.key.size() +
                (record.before ? record.before->size() : 0) +
                (record.after ? record.after->size() : 0) +
                (record.type == LogRecordType::kCheckpoint ? 8 : 0));
    put_u32(out, 0);  // length placeholder, patched below
    out.push_back(static_cast<std::byte>(record.type));
    put_u64(out, record.tx_id);
    put_u64(out, record.prev_lsn);
    if (record.type == LogRecordType::kCheckpoint) {
        put_u64(out, record.checkpoint_lsn);
    }
    if (record.type == LogRecordType::kUpdate) {
        put_u16(out, static_cast<std::uint16_t>(record.key.size()));
        put_bytes(out, record.key);
        out.push_back(record.before ? std::byte{1} : std::byte{0});
        if (record.before) {
            put_u16(out,
                    static_cast<std::uint16_t>(record.before->size()));
            put_bytes(out, *record.before);
        }
        out.push_back(record.after ? std::byte{1} : std::byte{0});
        if (record.after) {
            put_u16(out, static_cast<std::uint16_t>(record.after->size()));
            put_bytes(out, *record.after);
        }
    }
    const auto total =
        static_cast<std::uint32_t>(out.size() + 4);  // + CRC field
    out[0] = static_cast<std::byte>(total & 0xFF);
    out[1] = static_cast<std::byte>((total >> 8) & 0xFF);
    out[2] = static_cast<std::byte>((total >> 16) & 0xFF);
    out[3] = static_cast<std::byte>((total >> 24) & 0xFF);
    put_u32(out, crc32c(out));
    return out;
}

std::expected<DecodedRecord, ErrorState> decode_log_record(std::span<const std::byte> bytes) {
    if (bytes.size() < kLogRecordMinSize) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    const std::uint32_t total = load_u32(bytes, 0);
    if (total < kLogRecordMinSize || total > bytes.size()) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    const std::span<const std::byte> whole = bytes.first(total);
    const std::uint32_t stored_crc = load_u32(whole, total - 4);
    if (crc32c(whole.first(total - 4)) != stored_crc) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    const std::uint8_t type_byte = std::to_integer<std::uint8_t>(whole[4]);
    if (type_byte < 1 || type_byte > 4) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    DecodedRecord decoded;
    decoded.total_length = total;
    LogRecord& record = decoded.record;
    record.type = static_cast<LogRecordType>(type_byte);
    record.tx_id = load_u64(whole, 5);
    record.prev_lsn = load_u64(whole, 13);
    // The body is everything between the fixed header and the CRC.
    Reader reader{whole.subspan(kLogRecordHeaderSize,
                                total - kLogRecordHeaderSize - 4),
                  0};
    if (record.type == LogRecordType::kCheckpoint) {
        // The body is exactly the 8-byte recovery-point LSN; the
        // done() check below rejects any other body length, which
        // keeps the encoding canonical (an accepted record
        // re-encodes byte-exactly).
        if (!reader.u64(record.checkpoint_lsn)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
    }
    if (record.type == LogRecordType::kUpdate) {
        std::uint16_t key_length = 0;
        if (!reader.u16(key_length) || key_length == 0 ||
            key_length > kMaxKeySize) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
        if (!reader.take(key_length, record.key) ||
            !read_image(reader, record.before) ||
            !read_image(reader, record.after)) {
            return std::unexpected(ErrorState{Error::Corrupt});
        }
    }
    if (!reader.done()) {
        return std::unexpected(ErrorState{Error::Corrupt});
    }
    return decoded;
}

}  // namespace jomodb
