# Phase 0 spike: synchronization primitives.
# std.utils.lock.BlockingSpinLock is the stdlib mutex; std.atomic.Atomic
# covers atomic counters. There is no stdlib RW lock or condition
# variable in Mojo 1.2.0 (see PHASE0-NOTES.md).
from std.atomic import Atomic
from std.utils.lock import BlockingSpinLock


def main() raises:
    var lk = BlockingSpinLock()
    lk.lock(1)
    print("locked")
    print("unlock ok:", lk.unlock(1))  # expect True
    var counter = Atomic[Int64](41)
    print("fetch_add old:", counter.fetch_add(1))  # expect 41
    print("now:", counter.load())  # expect 42
