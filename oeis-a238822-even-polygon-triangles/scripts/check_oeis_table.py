#!/usr/bin/env python3
"""Compare the formula with a local copy of the OEIS A238822 b-file (n=1..100)."""
from pathlib import Path
import argparse

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("bfile", type=Path)
args = parser.parse_args()
table = {}
for line in args.bfile.read_text(encoding="utf-8").splitlines():
    line = line.split("#", 1)[0].strip()
    if line:
        n, value = map(int, line.split())
        assert n not in table, f"duplicate row {n}"
        table[n] = value
assert set(table) == set(range(1, 101)), "expected one row for each n=1..100"
for n in range(2, 101, 2):
    expected = (n // 2) * ((n + 1)**3 - 9*n + 5 - 12*(n % 5 == 0))
    assert table[n] == expected, (n, table[n], expected)
    print(n, table[n])
