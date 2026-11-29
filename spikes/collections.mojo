# Phase 0 spike: collections and byte manipulation.
# Dict, List, Span and String byte access as used by the page and
# WAL codecs.
from std.collections import Dict


def main() raises:
    var d = Dict[String, Int]()
    d["alpha"] = 1
    d["beta"] = 2
    print("dict:", d["alpha"], d["beta"], len(d))  # expect 1 2 2
    var xs = List[UInt8]()
    xs.append(10)
    xs.append(20)
    xs.append(30)
    var total = 0
    for b in xs:
        total += Int(b)
    print("list sum:", total)  # expect 60
    var s = String("key")
    print("string bytes:", len(s.as_bytes()))  # expect 3
