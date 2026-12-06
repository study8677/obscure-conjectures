from pathlib import Path
from collections import Counter
import json,sys
p=Path(sys.argv[1])
counts=[[0,12,135,81,54],[4,24,255,16,1314384],[8,9,15,0,1210]]
assert (p/'rank.txt').read_text().splitlines()==['SUMMARY '+' '.join(map(str,r)) for r in counts]
assert all(101%p for p in range(2,11))
A=[json.loads(s) for s in (p/'input.jsonl').read_text().splitlines()]
B=[json.loads(s) for s in (p/'remaining.jsonl').read_text().splitlines()]
assert len(A)==25 and len(B)==22
assert [r for r in A if set(r[:2])&{9,10}]==[[10,10,0,0,8,20],[8,10,0,0,6,22],[9,9,0,0,6,22]]
assert B==[r for r in A if not set(r[:2])&{9,10}]
assert 3*10>2*12 and 2*10>11+1
print('22 ordinary marked modes remain:',dict(sorted(Counter(r[-1] for r in B).items())))
