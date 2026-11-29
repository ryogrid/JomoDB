# Phase 0 spike: durability. FileHandle has no sync method, but its
# underlying Unix fd is public (`handle`), so libc fsync is reachable
# through the standard library FFI (std.ffi.external_call).
from std.ffi import external_call


def main() raises:
    var f = open("/tmp/jomodb_spike_sync.db", "rw")
    f.write_all(String("data").as_bytes())
    var rc = external_call["fsync", Int32](f.handle)
    print("fsync rc:", rc)  # expect 0
    f.close()
