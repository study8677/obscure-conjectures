"""Select only the exact local case IDs listed in a certificate."""
from pathlib import Path
import sys
cases = Path(sys.argv[1]).read_text().splitlines()
assert len(cases) == len(set(cases))
q = int(input())
records = []
for _ in range(q):
    header = input()
    a, b, _, _, m, _, p = header.split()
    lines = [input() for _ in range(2 + 2*int(m) + int(p))]
    if f"{a} {b}" in cases:
        records.append((f"{a} {b}", [header] + lines))
assert len(records) == len(cases) and {k for k, _ in records} == set(cases)
print(len(records))
by_id = dict(records)
for k in cases:
    print(*by_id[k], sep="\n")
