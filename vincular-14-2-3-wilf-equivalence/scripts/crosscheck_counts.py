#!/usr/bin/env python3
"""Compare literal enumeration, both independent C++ fixed-N counters, and growth."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
bound = int(sys.argv[1]) if len(sys.argv) > 1 else 12
if not 8 <= bound <= 15:
    raise SystemExit("Choose a comparison bound between 8 and 15.")

def run(*argv):
    return subprocess.run(argv, text=True, capture_output=True, check=True).stdout

def numeric(source):
    return {int(fields[0]): int(fields[1])
            for fields in (line.split() for line in source.splitlines())}

def pair_count(source):
    matches = re.findall(r'^n=(\d+) 2-14-3=(\d+) 14-2-3=(\d+)', source, re.M)
    return {int(n): (int(a), int(b)) for n, a, b in matches}

with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    for program in ("count", "count_frontier", "normalized_b"):
        subprocess.run(["c++", "-O2", "-std=c++20", str(here/(program+".cpp")),
                        "-o", str(root/program)], check=True)
    got = pair_count(run(str(root/"count"), "1", str(bound)))
    print(f"First independent C++ frontier through n={bound} complete", flush=True)
    fast_bound = max(bound, 14)
    other = pair_count(run(str(root/"count_frontier"), "1", str(fast_bound)))
    assert got == {n: other[n] for n in range(1, bound+1)}
    normalized = numeric(run(str(root/"normalized_b"), "22"))

expected = numeric(run(sys.executable, str(here/"active_a.py"), "22"))
assert set(expected) == set(normalized) == set(range(1, 23))
assert normalized == expected
alternate = numeric(run(sys.executable, str(here/"normalized_a.py"), "15"))
assert alternate == {n: expected[n] for n in range(1, 16)}
assert other == {n: (expected[n], expected[n]) for n in range(1, fast_bound+1)}
literal = [line.split()[:3] for line in run(sys.executable, str(here/"reference.py"), "8").splitlines()]
assert [list(map(int, fields)) for fields in literal] == [[n, expected[n], expected[n]] for n in range(1, 9)]
print("n  avoiders of each pattern")
print("0 1")
for n, count in expected.items():
    print(n, count)
print(f"PASS: literal Python 1..8; two C++ frontiers 1..{bound} and 1..{fast_bound}; alternate normalized A through n=15; two-parameter vs normalized B through n=22")
