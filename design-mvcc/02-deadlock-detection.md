# 02. Deadlock Detection

The enhanced lock manager lets lock requests **wait**
(`01-mvcc-2pl.md` section 1: the no-wait rule of the current design
is retired). Waiting makes deadlock possible, and this document
specifies how deadlocks are found and broken: the wait queues the
lock manager grows, the wait-for graph built from them, when
detection runs, how a victim is chosen, and what the victim
observes. Configuration keys are registered in `00-overview.md`
section 4: `deadlock.detection_interval_ms` (default 100) and
`tx.lock_wait_timeout_ms` (default 5000; 0 = wait indefinitely).

Scope statement, up front: **only key locks participate.** Page
latches and every other internal wait are explicitly excluded;
section 6 gives the argument for each exclusion, because the
exclusions are load-bearing — if a future change breaks one, this
document's detector is no longer complete.

## 1. Lock manager changes: wait queues

The striped table of the current design
(`jomodb-design/06` section 2.2; `src/lock_manager.hpp`) is kept:
64 stripes, one mutex per stripe, one entry per key. What changes
is the entry and the acquire path.

```cpp
struct Waiter {
    TxId tx;
    LockMode mode;              // requested mode
    bool upgrade = false;       // requester already holds Shared on this key
    bool granted = false;       // set by the grant pass
    bool victim = false;        // set by the deadlock detector
    std::condition_variable cv; // this waiter's own wakeup channel
};

struct LockEntry {
    std::vector<std::pair<TxId, LockMode>> holders;
    std::deque<std::shared_ptr<Waiter>> waiters;  // FIFO; upgrades at the head
};
```

Waiters are held by `std::shared_ptr` because three parties touch
a waiter — the waiting thread, the grant pass, and the detector —
and its lifetime must not depend on which of them acts last.

### 1.1 Acquire

`acquire(tx, key, mode)` replaces `try_acquire` and returns a
`LockResult` (section 5), not a bool:

1. Take the key's stripe mutex. If the manager is interrupted
   (section 5.3), fail immediately.
2. If the transaction already holds the key in an equal or
   stronger mode, succeed (as today). If it holds Shared and asks
   for Exclusive, this is an **upgrade** request: build a waiter
   with `upgrade = true` and insert it at the **head** of the
   queue (section 1.3).
3. Otherwise append a waiter to the tail of the entry's queue and
   run the grant pass (1.2). If the pass granted this waiter,
   succeed.
4. Otherwise wait on the waiter's condition variable (releasing
   the stripe mutex), against the deadline of section 5.2. On
   every wakeup, re-check under the stripe mutex, in this order:
   `victim` → fail as deadlock victim; `granted` → succeed;
   deadline passed → fail as timeout; manager interrupted →
   fail as interrupted. A waiter that fails removes itself from
   the queue and runs the grant pass before returning (its
   departure may unblock the queue behind it).

The uniform "enqueue, then let the grant pass decide" shape is
deliberate: there is no separate fast path to keep consistent
with the queued path. An uncontended request is granted by the
pass in the same critical section that enqueued it, so the cost
of uniformity is one deque operation.

### 1.2 Grant pass and the no-barging rule

The grant pass runs under a stripe's mutex whenever that stripe's
entries change (acquire, release, waiter departure). For the
entry in question it examines the queue head, repeatedly:

- The head waiter is **grantable** iff its request is compatible
  with every current holder (the grant rule of
  `jomodb-design/06` section 2.3, unchanged) — counting waiters
  granted earlier in this same pass as holders — and, for an
  upgrade waiter, the requester is the *only* holder besides
  itself.
- If grantable: move it to `holders` (an upgrade replaces the
  holder's mode), set `granted`, notify its condition variable,
  remove it from the queue, and examine the new head.
- If not: **stop.** The pass never skips a blocked head to grant
  a later, compatible waiter.

Strict FIFO with no skipping is a fairness decision, not an
oversight: a shared request queued behind an exclusive waiter
waits even when it is compatible with the current holders.
Allowing it through (barging) would let a stream of readers
starve a writer indefinitely. The price — head-of-line blocking
for compatible requests behind an incompatible head — is bounded
by the head waiter's own resolution (grant, timeout, or victim
selection), and is accepted.

One case is not barging and is not governed by this rule:
re-acquisition by an existing holder (section 1.1, step 2). A
transaction that already holds the key in an equal or stronger
mode never enters the queue at all — it is already counted among
the holders the grant rule checks — so its immediate success
neither jumps the queue nor starves anyone: the waiters behind it
were already waiting on that very holder.

### 1.3 Why upgrades jump the queue

An upgrade requester is already a holder: the shared lock it owns
is part of what every queued writer is waiting for. If the
upgrade queued behind those writers in FIFO order, the shape
"holder waits for queued writer, queued writer waits for holder"
would deadlock on *every* contended upgrade, not just on
genuine cycles, and the detector would spend its life breaking
a pattern the queue order itself manufactured. Placing the
upgrade at the head removes that manufactured cycle: the upgrade
waits only for the *other holders* to release (section 3's edge
rules reflect this). The genuine upgrade deadlock remains
possible — two shared holders of the same key both requesting
exclusive — and is exactly what the detector is for. The
alternative (strict FIFO for upgrades too) is OD-1 in section 8.

### 1.4 Release

`release_all(tx, keys)` keeps its current shape — one stripe
mutex at a time, never two — and gains one step: after removing
the transaction from an entry's holders, run that entry's grant
pass. An entry with no holders and no waiters is erased, as
today.

## 2. The wait-for graph

### 2.1 Nodes and edges

Nodes are transactions. A directed edge `T → U` means "T cannot
proceed until U's transaction ends or releases something". Edges
are derived from the lock table only, per waiting request
`W = (T, key, mode)`:

- **Holder edges.** For every holder `U ≠ T` of `key` whose held
  mode conflicts with `mode`: `T → U`.
- **Queue-order edges.** For every waiter `W'` ahead of `W` in
  `key`'s queue, `W'.tx ≠ T`, whose requested mode conflicts
  with `mode`: `T → W'.tx`. `W` cannot be granted before a
  conflicting earlier waiter is resolved, so it waits for that
  waiter just as surely as for a holder. Omitting these edges
  would miss real deadlocks that run through the queue (e.g.
  holder → queued writer → second key's holder).
- **Upgrade edges.** If `W` is an upgrade, only holder edges are
  emitted — against the other holders, never against queued
  waiters, because the upgrade sits at the head of the queue
  (1.3) and does not wait for them. Queued waiters behind the
  upgrade emit queue-order edges *to* the upgrader normally.

Under the MVCC design of `01`, the data path takes exclusive
locks only, so in practice the graph contains X-versus-X holder
and queue-order edges. The shared-mode and upgrade rules above
are specified anyway: the lock manager's contract retains both
modes (`01` section 6), and the detector must be correct for any
request mix the manager admits — a detector that silently
assumed X-only would become a latent bug the day a shared-lock
user appears (OD-2 in `01-mvcc-2pl.md` is precisely such a user).

### 2.2 Construction: snapshot by stripe scan

The detector builds the graph **on demand**, per detection run,
by scanning the lock table: for each stripe in turn, take its
mutex, copy every entry's holders and waiters (transaction,
mode, queue position, upgrade flag) into a local structure,
release the mutex, move on. It never holds two stripe mutexes at
once — the same discipline as `release_all` — and it runs the
cycle search on its private copy, holding no lock-manager mutex
while it thinks. Consequences:

- The graph is a composite of per-stripe instants, not one atomic
  instant. An edge can be stale by the time the search runs.
  Section 4.3 handles this (re-verification before any abort).
- No incremental graph maintenance exists anywhere: the lock
  manager's hot path pays nothing for detection. At this design's
  scale (64 stripes, entries bounded by live keys under
  contention) a full scan per run is cheap and, above all,
  obviously correct — there is no second data structure to keep
  in sync with the queues.

## 3. When detection runs

Two triggers, one mechanism (build graph per section 2, find
cycles per section 4, resolve per section 5):

1. **The deadlock sweep (guaranteed).** The background scheduler
   of `00-overview.md` section 6 runs one detection pass every
   `deadlock.detection_interval_ms` (default 100 ms). This is
   the mechanism of record: any persistent cycle is found within
   one interval plus scan time.
2. **On-wait check (latency optimisation).** A thread whose
   request is about to block first runs a targeted check: build
   the graph, then search only for a cycle reachable from its own
   transaction. The rationale is that if this request closes a
   cycle, the cycle exists *now* and involves the requester;
   waiting up to 100 ms for the sweep would be pure latency. If
   the targeted check finds a cycle, it is resolved exactly as a
   sweep would resolve it — the victim is chosen by section 5's
   criteria and is not necessarily the requester.

The on-wait check is an optimisation, not a correctness
requirement; OD-3 records the option of dropping it.

## 4. Cycle detection and resolution

### 4.1 Algorithm

Iterative depth-first search over the snapshot graph with
three colours (white/grey/black), an explicit stack, and parent
pointers. Encountering a grey node closes a cycle; the cycle's
members are the nodes on the stack from that node to the top.
(Equivalently: find strongly connected components and report any
component of size > 1, plus self-loops — a transaction never
waits for itself in this construction, so size > 1 is the only
case. DFS is specified because it yields the member list
directly and is the shorter code.)

### 4.2 Resolving all cycles in one run

A run processes the graph until no cycle remains in it:
find a cycle, choose one victim (section 5), remove the victim
node from the graph, repeat. Disjoint cycles each lose one
victim per run. The victim is then flagged in the real lock
table (4.3); removing it from the *snapshot* graph is what lets
the same run find the next cycle without rescanning the table.

### 4.3 Re-verification before flagging

Because the graph is a composite snapshot (2.2), a found cycle
might combine edges that never coexisted. Before flagging a
victim, the detector re-checks the cycle against the live table:
for each edge of the cycle, re-take that key's stripe mutex and
confirm the edge still exists (the holder/queue relationship it
came from is still present). If any edge has dissolved, the
cycle is abandoned for this run — the next sweep or on-wait
check will find whatever is actually there. Only a cycle whose
edges all re-verify gets a victim.

This reduces false positives to a narrow residual window (an
edge dissolving between re-verification and flagging), it does
not eliminate them. Section 7 explains why that is acceptable.

## 5. Victim selection and what the victim observes

### 5.1 Criteria

Among the members of one cycle, the victim is chosen by the
following ordered criteria (the detector reads the inputs from
the transaction manager's live registry — per-transaction counts
of WAL records written and locks held are already tracked there
or trivially derived from the transaction state):

1. **Least work lost**: fewest Update records written (the
   transaction's WAL chain length; its created-version list in
   `01` section 4.2 is the same count for version-creating
   writes). Undo cost and lost work both scale with this, so it
   dominates.
2. **Fewest locks held** (cheapest release, least disturbance
   to other waiters' graphs).
3. **Youngest transaction** (largest transaction ID — IDs are
   monotone in begin order, so this is well-defined): among
   equals, abort the most recent arrival.

The transaction whose request triggered an on-wait check
receives no bonus and no penalty; the criteria are the whole
policy. This determinism is deliberate: victim choice is
observable behaviour (it decides whose `TxAborted` an application
sees), so it should be explainable from the rule, not from
timing accidents.

### 5.2 Flagging, and who runs the abort

The detector never aborts another transaction directly. To
victimize `T`, it re-takes the stripe mutex of the key `T` is
queued on, finds `T`'s waiter still in the queue and ungranted,
sets its `victim` flag, and notifies its condition variable. If
the waiter is no longer there — it was granted in the meantime —
the cycle has already dissolved and the flagging is skipped.

`T`'s own thread wakes in `acquire`'s wait loop, sees `victim`,
removes its waiter, runs the grant pass for that entry, and
returns `LockResult::kDeadlockVictim` from `acquire`. The
transaction layer then runs the ordinary abort procedure
(`01` section 4.3 rule 2; ARIES undo per `04-aries-recovery.md`)
on its own thread, in its own context — no cross-thread surgery
on transaction state exists anywhere in the design. The
operation that was blocked (a `Put` or `Delete`) returns
**`Error::TxAborted`** through the existing `std::expected`
API — the same enumerator the current design uses for a no-wait
conflict, so the public error taxonomy is unchanged and callers
need no new case. That the cause was a deadlock (rather than a
timeout, 5.3) is recorded in the internal `LockResult` and in the
server text log at `WARN` (`00-overview.md` section 5: "each
deadlock detection that aborts a victim"), not in the public
error.

Retry is the application's business, exactly as today
(`jomodb-design/06` section 3): the library never retries a
victimised transaction internally.

### 5.3 Timeouts and interruption

Two other wake reasons share the wait loop, and both end the
transaction the same way (abort procedure, then an error from
the blocked operation):

- **Lock-wait timeout.** Each wait has a deadline of
  `tx.lock_wait_timeout_ms` from enqueue (default 5000 ms; 0 =
  no deadline). It is a **per-request** budget: a transaction
  that waited 4 s for one key gets a fresh 5 s for the next.
  On expiry the waiter removes itself, runs the grant pass, and
  `acquire` returns `LockResult::kTimeout`; the caller sees
  `Error::TxAborted`, indistinguishable from a victim abort at
  the API — deliberately, because the recovery action (retry the
  transaction) is identical. The text log distinguishes them.
  The timeout is a backstop, not the mechanism: with the sweep
  at 100 ms, a genuine cycle is broken long before 5 s. The
  timeout exists for pathological cases (a holder that is alive
  but stuck for non-lock reasons) and as insurance if detection
  itself is ever impaired.
- **Interruption.** `Db::shutdown` must not wait behind blocked
  lock requests: before its abort pass it calls the lock
  manager's `interrupt_all_waits()`, which sets a manager-wide
  flag (all current waiters wake with `LockResult::kInterrupted`
  and all future acquires fail fast) — the blocked operations
  unwind through the ordinary abort path on their own threads,
  after which shutdown's abort pass finds no transaction still
  inside the lock manager. The caller-visible result in this
  case is `Error::DbClosed`, via the transaction layer's
  existing closing-state check.

## 6. What does not participate — and why that is sound

The wait-for graph contains key-lock edges only. Each excluded
wait is listed with the reason no cycle can pass through it. The
whole exclusion rests on a single load-bearing clause:

> **No thread ever waits for a key lock while holding a page
> latch.**

Writers acquire their key locks *before* descending and wait
there latch-free; readers take no key locks at all (`01`
section 6). A mixed lock↔latch cycle would need exactly the edge
that clause forbids — "holds a latch, waits for a lock" — so no
cycle can pass from the lock graph into a latch wait and back.
What remains is only whether the excluded waits can cycle among
themselves; each bullet below answers that for its wait kind.

- **Page latches** (`std::shared_mutex` per buffer-pool frame).
  Excluded. Latch acquisition follows one fixed order everywhere
  — top-down through the tree, then left-to-right within a level
  (`jomodb-design/03` section 6) — and an acquisition discipline
  that respects a single partial order is a DAG: latch-only
  cycles are impossible by construction, the standard B-link
  argument, unchanged from the current design. Mixed cycles are
  excluded by the clause above.
- **The root latch** (guards the root PageID value only).
  Excluded: held only to copy or swap an ID, never across any
  wait.
- **Lock-manager stripe mutexes, the status-table mutex, the
  allocator mutex.** Excluded: held only for short in-memory
  work, never across a lock wait, a latch wait, or I/O.
- **The log manager's condition variable** (appends/flushes
  waiting on an in-flight out-of-buffer write,
  `jomodb-design/05` section 4). Excluded: a thread holding key
  locks *can* wait here (a committing transaction flushes while
  holding its locks), but the chain terminates — the in-flight
  writer is a thread performing file I/O that waits for no lock,
  latch, or append slot, and flush targets only ever advance.
  No edge leads from this wait back to a key lock, so no cycle
  can include it.
- **Buffer-pool frame waits / `Error::BufferFull`.** Excluded:
  fetch failure is an error return, not a wait (the abort path's
  bounded retry on `BufferFull` is a sleep-and-retry loop, which
  cannot be half of a deadlock — it always terminates). Page
  write-back is performed by the pool on its own path: it first
  waits on `flush_up_to(pageLSN)` — the log-manager wait of the
  previous bullet, whose chain terminates at a thread performing
  file I/O that waits for no lock or latch — and then on its own
  file I/O. Write-back holds the frame's latch while writing but
  never requests a key lock, so by the load-bearing clause no
  cycle passes through it either.

Design constraint, stated for future maintainers: if any change
lets a thread wait for a key lock while holding a page latch (or
wait for a latch while blocked in a way that depends on a key
lock's holder), the exclusions above collapse and latches must
join the graph. The scan-lock removal in `01` section 6 is what
makes the current shape safe; do not reintroduce lock requests
from inside the tree layer.

## 7. False positives, false negatives, starvation

- **False positives** (aborting a transaction that was not, at
  flagging time, in a real cycle) can arise only from the
  composite-snapshot construction (2.2), narrowed by
  re-verification (4.3). Their cost is bounded and safe: one
  unnecessary abort, reported as `Error::TxAborted` — an outcome
  every caller must already handle. Detection precision is an
  availability concern, never a correctness one: aborting any
  transaction at any point is always a legal outcome in this
  system, so the detector is designed for simplicity of the
  common path rather than for proof-grade precision.
- **False negatives** (a cycle the detector misses) cannot
  persist: a cycle that dissolves before the next sweep was
  never a deadlock, and a cycle that persists is re-examined
  every `deadlock.detection_interval_ms` and at every on-wait
  check by its future members. Worst-case detection latency is
  one interval plus a table scan; the 5 s lock-wait timeout is
  the outer bound even if detection fails entirely.
- **Starvation of non-deadlocked waiters** is prevented by the
  queue discipline: strict FIFO, no barging (1.2). A waiter not
  in a cycle is granted once every conflicting holder and every
  conflicting waiter ahead of it finishes — and each of those
  finishes in bounded time, because a transaction ends by
  committing, aborting, timing out, or being victimised.
- **Repeated victimisation.** The library cannot recognise an
  application's retried transaction as "the same" work — each
  `Db::begin` is a new transaction ID. Least-work-first
  victimisation can therefore, under sustained contention on the
  same keys, pick a retried transaction again while it is still
  small. The mitigations are the criteria themselves (a retry
  that has redone its writes is no longer the least-work member)
  and FIFO fairness for the waits in between; a hard guarantee
  would require retry identity the API does not have. This is an
  accepted limitation, stated so applications with hot keys know
  to retry with backoff.

## 8. Open decisions

- **OD-1 — Upgrade queue position.** Chosen: upgrades go to the
  head of the wait queue (1.3). Alternative: strict FIFO for
  upgrades too — one rule for all requests, at the cost of a
  manufactured deadlock on every contended upgrade, resolved by
  aborting someone each time. The head-of-queue rule is the
  common practice (it mirrors how production lock managers treat
  conversions), but the simpler rule is defensible in a
  readability-first codebase; owner's call.
- **OD-2 — Victim criterion order.** Chosen: least work, then
  fewest locks, then youngest (5.1). Alternatives seen in
  production systems: youngest-first (cheapest to reason about,
  discards the work signal), or "the requester that closed the
  cycle is the victim" (no table scan of other transactions'
  stats needed, but it punishes the transaction that merely
  arrived last into a cycle others built). The chosen order
  minimises lost work; the alternatives minimise mechanism.
- **OD-3 — Drop the on-wait check?** The sweep alone bounds
  detection latency at ~100 ms with default configuration. The
  on-wait targeted check (section 3) removes that latency for
  the common case at the cost of a graph build per blocking
  request. Keeping both is the recommendation (the build is
  shared code with the sweep); dropping the on-wait check is a
  legitimate simplification if profiling ever indicts it.
- **OD-4 — Grant-pass skipping.** Chosen: strict FIFO, no
  skipping (1.2). Alternative: let a grantable later waiter pass
  a blocked head (better reader throughput under MVCC's
  shared-lock-free reads this matters only for writer queues),
  with writer-starvation risk managed by a skip limit. Rejected
  for now: fairness by construction beats fairness by counter.
- **OD-5 — Timeout granularity.** Chosen: per-request budget,
  reset at each acquire (5.3). Alternative: a per-transaction
  cumulative wait budget, which bounds a transaction's total
  blocked time but aborts transactions that waited politely
  through several unrelated contentions. Per-request is the
  less surprising semantics for a `tx.*` configuration key.
