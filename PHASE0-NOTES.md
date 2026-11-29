# Phase 0 Notes — Mojo Standard Library Verification

Pinned toolchain: **Mojo 1.2.0 (2016d0cd)**, x86_64 Linux.
Spike programs are under `spikes/` and were run against this version.

All standard library imports in Mojo 1.2 live under the `std.` package
prefix (e.g. `from std.ffi import external_call`). The `fn` keyword no
longer exists; `def` is used for all functions. Pointers carry origin
parameters (`Span[UInt8, _]`, `UnsafePointer` is deprecated in favour
of `Pointer`).

## 1. File I/O — OK

`std.io.file` provides `open(path, mode) -> FileHandle` with modes
`"r"`, `"w"`, `"rw"`, `"a"`. Verified behaviour (`spikes/file_io.mojo`
exercises `"r"`, `"w"` and `"rw"`):

- `"rw"` creates the file if it is missing and does **not** truncate
  an existing file.
- `seek(offset, whence)` with `std.os.SEEK_SET / SEEK_CUR / SEEK_END`;
  seeking to `SEEK_END` returns the file size.
- Positioned overwrite via `seek` + `write_all(span)` (which loops
  over partial writes per its API contract) or `write_once` (a single
  write syscall).
- Reads: `read(size) -> String`, `read_bytes(size) -> List[UInt8]`, and
  `read(...)` into a caller-provided buffer (`Array`/`Span`).

This covers everything the disk manager needs: page read/write at
offsets, WAL append (seek to end + write), and file-size queries.

## 2. Durability (fsync) — OK, via stdlib FFI (decision D2 route)

`FileHandle` has no sync method, but its underlying Unix file
descriptor is a public field (`handle: Int`). libc `fsync` through the
standard library FFI works (`spikes/fsync_ffi.mojo`, return code 0):

```mojo
from std.ffi import external_call
var rc = external_call["fsync", Int32](file.handle)
```

This uses only the standard library (`std.ffi`); no third-party code.
The disk manager will use this route for both files. `fdatasync` is
reachable the same way if ever needed. (Open decisions D1/D2 note that
whether FFI-to-libc counts as "standard library only" is the project
owner's reading to confirm; this route is the design's own recommended
fallback. The confirmation is tracked in `TODO.md`.)

## 3. Synchronization — OK in spin-lock form (decision D1, part 1)

- Mutex: `std.utils.lock.BlockingSpinLock` with
  `lock(owner: Int)` / `unlock(owner: Int) -> Bool`, built on
  `std.atomic.Atomic`. Verified in `spikes/sync_primitives.mojo`.
- Atomics: `std.atomic.Atomic[T]` (`load`, `store`, `fetch_add`
  verified in the spike; the stdlib also provides `fence` and
  memory-ordering types).
- **No read/write lock and no condition variable exist in the Mojo
  1.2.0 standard library** (checked against the official stdlib index).
  The project's own `sync` wrapper module will therefore build:
  - the mutex as a direct `BlockingSpinLock` wrapper,
  - the page RW latch on top of `Atomic` state + spin waiting
    (`std.utils.lock.SpinWaiter`, with `std.time.sleep` backoff),
  - the buffer pool's load-wait as a state flag + spin/sleep loop
    (waits are bounded by a single page load, so spinning is bounded
    and short).

## 4. Threads — no stdlib spawn API (decision D1, part 2 — deferred)

Mojo 1.2.0's standard library has **no thread-spawning API**: there is
no `std.thread` / `std.threading` / `std.concurrent` module, no
`parallelize`, and no task-group API in the stdlib index.

Impact assessment:

- The **library itself never spawns threads** — host applications call
  `Tx` methods from their own threads, and all JomoDB synchronization
  is in-process (item 3). Phases 1–3 are unaffected.
- Only the Phase 4 multithreaded stress test needs to create threads
  from Mojo code. Candidate routes, to be settled in Phase 4:
  (a) `pthread_create` via `std.ffi` — calling libc works (item 2),
  but passing a Mojo `def` as the C start routine needs the
  origin-annotated callback signature, which did not elaborate in the
  Phase 0 attempts (the failing probes are not committed as spikes —
  they fail to compile by construction, so this note is the evidence
  for the negative result); (b) drive the stress test from a Python harness
  through Mojo's Python interop with the library built as a shared
  library; (c) fall back to deterministic interleaving tests (which
  already cover the lock-manager semantics) plus process-level tests.
- The 8-thread mutex counter test from the plan is deferred to
  Phase 4 together with this decision.

## 5. Collections / bytes / CRC-32C — OK

`List`, `Dict`, `Span`, `String` byte access (`String.as_bytes()`) all
work as expected (`spikes/collections.mojo`). A hand-written
table-driven CRC-32C (reflected polynomial `0x82F63B78`) matches the
standard test vector (`spikes/crc32c.mojo`): CRC-32C of `"123456789"`
is `0xE3069283`.

## 6. Race detection — available

`mojo build --sanitize` in 1.2.0 supports `address` (memory issues)
and `thread` (multi-threading issues). Phase 4's stress test can
therefore run under the thread sanitizer, as the plan intends.

## Conclusion

Items 1, 2, 3 and 5 have stdlib routes, and item 6 confirms the
thread sanitizer the plan asks about; the architecture in
`jomodb-design/01-architecture.md` stands, with all stdlib touchpoints
confined to the disk manager and the `sync` wrapper module as planned.
Item 4 is deferred to Phase 4 as a test-harness question only.
