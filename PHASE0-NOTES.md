# Phase 0 Notes — Rust toolchain and smoke check

This file records the Rust Phase 0 (see
`jomodb-design/09-implementation-plan.md`). It replaces the Mojo-era
Phase 0 notes, which are preserved in the git history at commit
`a0232846`.

## Toolchain

- rustc 1.100.1 (20ddd0171 2026-11-25), cargo 1.100.1
- Edition 2021, x86-64 Linux
- No external crates; the library carries `#![forbid(unsafe_code)]`.

## Smoke tests

`tests/smoke.rs` (kept for the life of the project) mirrors the five
Phase 0 items of the implementation plan. All five pass:

1. Positioned I/O via `std::os::unix::fs::FileExt`
   (`write_all_at` / `read_exact_at`) and file size via metadata.
2. Durability: `File::sync_all` (fsync) and `File::sync_data`
   (fdatasync) complete without error.
3. Synchronization: `Mutex`, `RwLock` (multiple readers / single
   writer), `Condvar` wait/notify round-trip.
4. Threads: 8 `std::thread` workers incrementing a mutex-guarded
   counter; the total is exact (200,000) after joining. Only the
   tests spawn threads — the library spawns none.
5. Collections/bytes (`HashMap`, `Vec<u8>`) and a hand-written
   CRC-32C (const-fn table) matching the standard test vector
   `0xE3069283` for `"123456789"`.

## Conclusion

Every primitive the design needs is stable std: threads, `RwLock`,
`Condvar`, atomics, positioned I/O and fsync. Open decisions D1 and
D2 (thread/synchronization availability, fsync mechanism) are
therefore resolved by the standard library — see
`jomodb-design/10-open-decisions.md`. Phase 1 can proceed on the
Cargo skeleton committed alongside these notes.
