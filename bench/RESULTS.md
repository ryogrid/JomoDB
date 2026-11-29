# Throughput benchmark results (Phase 4)

Benchmark: `jomodb-bench` (bench/throughput.cpp), built with the
project's default build. Each configuration runs 3 times; the
median committed ops/sec is reported. Each thread runs a fixed
4000 committed transactions (1500 for shared-write) after a
warm-up that is not timed: 300 transactions per thread for the
disjoint workloads, 100 read-modify-write attempts per thread
for shared-write. A transaction here is
one single-key read-modify-write (write workloads) or one
single-key read (disjoint-read), committed through the full WAL
path.

## Environment

- Machine: Muse's Linux VM (shared host)
- CPU: AMD EPYC 9D25, `nproc` = 4 logical cores
- **Caveat: the VM has a shared ~1.5-CPU quota** — the process can
  consume at most about 1.5 cores no matter how many threads it
  runs. Scaling expectations must be read against the quota, not
  against `nproc`.
- Kernel: Linux 7.0.0-44-generic x86_64
- Compiler: g++ 13.3.0, `-std=c++23`
- Database files under /tmp (tmpfs; fsync is nearly free there, so
  these numbers do not include real device sync latency)

## Results (project Debug build)

Committed ops/sec, median of 3 runs:

| Workload       | 1 thread | 2 threads | 4 threads | 8 threads |
|----------------|---------:|----------:|----------:|----------:|
| disjoint-write |   16,584 |    20,424 |    20,021 |    17,698 |
| disjoint-read  |   71,520 |   106,977 |    88,482 |    91,551 |
| shared-write   |   20,254 |    27,689 |    16,350 |    17,809 |

A Release (-O2) build of the same benchmark gives the same shape
at higher absolute rates (disjoint-write 131k / 178k / 128k /
114k; disjoint-read 709k / 860k / 431k / 475k), with much noisier
repetitions because each repetition finishes in tens of
milliseconds.

Aborts: zero in both disjoint workloads at every thread count (no
lock conflicts, as constructed). Shared-write aborts grow with
contention (about 200 aborted attempts per 3000 commits at 2
threads; about 8900 per 12000 at 8 threads) — expected no-wait
behaviour on 16 hot keys.

## Scaling attribution (D15)

The disjoint workloads do **not** scale to 4 threads on this
machine, and the evidence attributes the plateau to the VM's CPU
quota, not to lock, latch, or pool contention and not to commit
sync:

1. **The quota is already saturated at 2 threads.** Process CPU
   time / wall time is 1.0 at 1 thread and about 1.5 from 2
   threads on (disjoint-write, Debug: 0.59 s CPU / 0.39 s wall at
   2 threads; 1.08 / 0.80 at 4). The process is consuming the full
   ~1.5 cores the quota allows; more threads cannot add CPU.
2. **Per-operation CPU cost is roughly constant** (disjoint-write,
   Debug: about 59 µs of CPU per committed transaction at 1
   thread, 74 µs at 2, 68 µs at 4). Contention on a mutex or
   latch would show up as growing per-operation CPU (spinning,
   retries); it does not, and the disjoint workloads record zero
   aborts.
3. **The read control plateaus at the same point.** Disjoint-read
   transactions write no WAL records and perform no commit sync
   at all, yet they plateau at the same thread count as the write
   workloads. Commit fsync is therefore not the bottleneck on
   this machine (and /tmp being tmpfs makes sync cheap anyway).

In other words: on an unquota'd 4-core machine the D15 acceptance
shape (near-linear scaling of the disjoint workloads up to the
core count) remains the expectation from the design — per-entry
striped locks, per-page latches, an O(1)-metadata pool mutex, and
batched commit syncs — but it cannot be demonstrated on this VM,
whose ~1.5-CPU quota caps aggregate throughput from 2 threads
onward. The shared-write workload is contention-bound by
construction (16 keys, no-wait aborts retried by the harness) and
is reported for reference, not against the D15 criterion.
