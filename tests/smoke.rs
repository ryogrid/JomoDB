#![forbid(unsafe_code)]
//! Phase 0 smoke tests, mirroring `jomodb-design/09-implementation-plan.md`
//! Phase 0 items 1–5: verify that the Rust standard library provides
//! everything the design needs — positioned file I/O, durability
//! sync, synchronization primitives, threads, collections/bytes and
//! CRC-32C — with no external crates and no `unsafe` code.
//! Kept for the life of the project.

use std::collections::HashMap;
use std::fs::OpenOptions;
use std::os::unix::fs::FileExt;
use std::sync::{Arc, Condvar, Mutex, RwLock};
use std::thread;

fn scratch(name: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!("jomodb-smoke-{}-{}.bin", std::process::id(), name))
}

// Item 1: positioned I/O via FileExt (the API the disk manager rests on).
#[test]
fn positioned_io_fileext() {
    let path = scratch("positioned");
    let f = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(true)
        .open(&path)
        .unwrap();
    f.write_all_at(b"ABCD", 0).unwrap();
    f.write_all_at(b"Z", 1).unwrap();
    assert_eq!(f.metadata().unwrap().len(), 4);
    let mut buf = [0u8; 4];
    f.read_exact_at(&mut buf, 0).unwrap();
    assert_eq!(&buf, b"AZCD");
    drop(f);
    std::fs::remove_file(&path).unwrap();
}

// Item 2: durability syncs complete without error.
#[test]
fn file_sync() {
    let path = scratch("sync");
    let f = OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .open(&path)
        .unwrap();
    f.write_all_at(b"jomodb", 0).unwrap();
    f.sync_all().unwrap();
    f.sync_data().unwrap();
    drop(f);
    std::fs::remove_file(&path).unwrap();
}

// Item 3: Mutex, RwLock (multiple readers / single writer), Condvar.
#[test]
fn sync_primitives() {
    let m = Mutex::new(1u32);
    *m.lock().unwrap() += 1;
    assert_eq!(*m.lock().unwrap(), 2);

    let rw = RwLock::new(0u32);
    *rw.write().unwrap() = 7;
    assert_eq!(*rw.read().unwrap(), 7);
    assert_eq!(*rw.read().unwrap(), 7);

    let pair = Arc::new((Mutex::new(false), Condvar::new()));
    let p2 = Arc::clone(&pair);
    let waiter = thread::spawn(move || {
        let (lock, cvar) = &*p2;
        let mut ready = lock.lock().unwrap();
        while !*ready {
            ready = cvar.wait(ready).unwrap();
        }
        42
    });
    {
        let (lock, cvar) = &*pair;
        *lock.lock().unwrap() = true;
        cvar.notify_one();
    }
    assert_eq!(waiter.join().unwrap(), 42);
}

// Item 4: 8 std::thread workers on a mutex-guarded counter; exact total.
#[test]
fn eight_thread_mutex_counter() {
    let counter = Arc::new(Mutex::new(0u64));
    let mut handles = Vec::new();
    for _ in 0..8 {
        let c = Arc::clone(&counter);
        handles.push(thread::spawn(move || {
            for _ in 0..25_000 {
                *c.lock().unwrap() += 1;
            }
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    assert_eq!(*counter.lock().unwrap(), 200_000);
}

// CRC-32C (Castagnoli), reflected polynomial 0x82F63B78, table-driven.
// The table is built at compile time by a const fn.
const fn build_crc32c_table() -> [u32; 256] {
    let mut table = [0u32; 256];
    let mut i = 0usize;
    while i < 256 {
        let mut c = i as u32;
        let mut k = 0;
        while k < 8 {
            c = if c & 1 != 0 { 0x82F63B78 ^ (c >> 1) } else { c >> 1 };
            k += 1;
        }
        table[i] = c;
        i += 1;
    }
    table
}

static CRC32C_TABLE: [u32; 256] = build_crc32c_table();

fn crc32c(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in data {
        crc = CRC32C_TABLE[((crc ^ b as u32) & 0xFF) as usize] ^ (crc >> 8);
    }
    crc ^ 0xFFFF_FFFF
}

// Item 5: collections/bytes handling and the CRC-32C test vector.
#[test]
fn collections_and_bytes() {
    let mut map: HashMap<String, Vec<u8>> = HashMap::new();
    map.insert("key".to_string(), vec![1, 2, 3]);
    assert_eq!(map.get("key").unwrap(), &vec![1, 2, 3]);
    assert!(map.get("absent").is_none());

    let mut bytes: Vec<u8> = Vec::new();
    bytes.extend_from_slice(b"jomo");
    bytes.extend_from_slice(b"db");
    assert_eq!(&bytes[..], b"jomodb");
    assert_eq!(&bytes[2..4], b"mo");

    assert_eq!(crc32c(b"123456789"), 0xE306_9283);
}
