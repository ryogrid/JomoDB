# Phase 0 spike: file I/O with std.io.file.FileHandle.
# Verifies: open modes, create-if-missing under "rw", no truncation,
# seek + positioned write (write_all and write_once), read back as
# String, as bytes, and into a caller buffer, size via SEEK_END.
from std.os import SEEK_CUR, SEEK_END


def main() raises:
    var path = "/tmp/jomodb_spike_file.db"
    with open(path, "w") as f:
        f.write("ABCD")
    # "rw" opens an existing file without truncating it.
    var f = open(path, "rw")
    _ = f.seek(0)
    f.write_all(String("XY").as_bytes())
    var written = f.write_once(String("Z").as_bytes())
    print("write_once wrote:", written)  # expect 1; content now XYZ D-> position 3
    _ = f.seek(0)
    print("content:", f.read(4))  # expect XYZD (Z overwrote C)
    print("size:", f.seek(0, SEEK_END))  # expect 4
    f.close()
    # Reopen read-only and read as bytes and into a caller buffer.
    var g = open(path, "r")
    var bytes = g.read_bytes(2)
    print("read_bytes:", len(bytes), bytes[0], bytes[1])  # expect 2, 'X', 'Y'
    _ = g.seek(1, SEEK_CUR)  # skip 'Z', land on 'D'
    var buf = Array[UInt8, length=1](fill=0)
    var n = g.read(buf)
    print("buffer read:", n, buf[0])  # expect 1, 'D'
    g.close()
    # "rw" also creates a missing file.
    var h = open("/tmp/jomodb_spike_new.db", "rw")
    print("created missing file, fd:", h.handle)
    h.close()
