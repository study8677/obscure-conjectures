import json,gzip
from pathlib import Path
from system import cases,system,dot

P,C=cases()
proof={}
for line in (line for f in sorted(Path('certificates').glob('dual-*.jsonl.gz')) for line in gzip.open(f,'rt')):
    i,entries=json.loads(line)
    assert isinstance(i,int) and 0<=i<len(C) and i not in proof
    assert all(len(e)==2 and type(e[0]) is int and type(e[1]) is int for e in entries)
    assert len(entries)==len({j for j,_ in entries})
    proof[i]=entries
for i,entries in sorted(proof.items()):
    J,L=C[i]
    A,b,R,M=system(J,L)
    assert all(0<=j<len(b) and (j<R or x>=0) for j,x in entries)
    assert sum(b[j]*x for j,x in entries)<0
    assert all(sum(A[j][k]*x for j,x in entries)>=0 for k in range(M))
cix={c:i for i,c in enumerate(C)}
remaining=[(i,[cix[c] for c in p])for i,p in enumerate(P)if all(cix[c]not in proof for c in p)]
print(f'{len(P)} base configurations; {len(C)} distinct connected components; {len(proof)} exact component certificates.')
print('Remaining base configurations:',remaining)
assert len(proof)==137 and not remaining
