from pathlib import Path
from collections import Counter
import json,sys
P=Path(sys.argv[1])
R=[tuple(map(int,s.split()))for s in (P/'input.txt').read_text().splitlines()[3:]]
assert len(R)==171
S=[r for r in R if r[4]==0]
assert len(S)==112
T=[r for r in S if not(r[2] or r[3]) or r[0]+r[1]-r[2]-r[3]<=12]
assert len(T)==25
A=[r for r in T if r[2] or r[3]]
assert A==[(2,19,0,9,0,24),(2,17,0,7,0,26),(2,17,0,8,0,26)]
assert (118//3)//2*2==38
case=[]
for a,b,p,q,c,k in A:
    assert a==2 and not(p or c)
    j=a+b-q
    cap=b-2*q+2*(12-j)
    assert a+cap<45-38
    case.append(dict(row=(a,b,p,q,c,k),axes=j,other_odd_host_cap=cap))
U=[r for r in T if r not in A]
assert len(U)==22 and all(a+b>=19 and not(p or q or c) for a,b,p,q,c,k in U)
record={'bipartite_count':len(S),'axes_count':len(T),'small_attached_cases':case,'pure_rows':U}
print(json.dumps(record,indent=2,sort_keys=True))
if len(sys.argv)>2:assert json.loads((P/'certificate.json').read_text())==json.loads(json.dumps(record))
