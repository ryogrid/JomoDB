# Phase 0 spike: hand-written table-driven CRC-32C (Castagnoli,
# reflected polynomial 0x82F63B78), checked against the standard
# test vector: CRC-32C("123456789") == 0xE3069283.


def build_table() -> List[UInt32]:
    var table = List[UInt32](capacity=256)
    for i in range(256):
        var crc = UInt32(i)
        for _ in range(8):
            if crc & 1:
                crc = (crc >> 1) ^ 0x82F63B78
            else:
                crc = crc >> 1
        table.append(crc)
    return table^


def crc32c(table: List[UInt32], data: Span[UInt8, _]) -> UInt32:
    var crc = UInt32(0xFFFFFFFF)
    for b in data:
        crc = table[Int((crc ^ UInt32(b)) & 0xFF)] ^ (crc >> 8)
    return crc ^ 0xFFFFFFFF


def main() raises:
    var table = build_table()
    var v = crc32c(table, String("123456789").as_bytes())
    print("crc32c(123456789) =", v)
    if v != 0xE3069283:
        raise Error("CRC-32C test vector mismatch")
    print("test vector OK")
