from pathlib import Path
from itertools import combinations_with_replacement,product
import json,sys
p=Path(sys.argv[1])
R=[json.loads(s) for s in (p/'input.jsonl').read_text().splitlines()]
assert len(R)==21
assert all(a in {1,2,3} and b in {12,13,14,15,16,17} and not (p or c)
           for a,b,p,q,c,k in R)
assert all((a==2)==(b%2==0) for a,b,p,q,c,k in R)
assert all(b in {13,17} for a,b,p,q,c,k in R if a==3)
assert all(a==1 for a,b,p,q,c,k in R if b==15)
assert 4*17<80
M=[[],[]]
uncut=[]
for m in (5,6):
 for D in combinations_with_replacement(range(12,18),m):
    if sum(D)!=80:continue
    uncut.append(D)
    E=[d for d in D if d%2==0]
    O=[d for d in D if d%2]
    # Weight 12 cannot be an isolated all-attachment host.
    # Ordinary weight-two ports can connect only to even major hosts.
    cap=[range(0,d+1,2) if d in (14,16) else [d] for d in E]
    if not any(not Z or 2*max(Z)<=sum(Z) for Z in product(*cap)):
        continue
    M[m-5].append({"major_weights":D,"even_hosts":len(E),
                   "degree_three_port_capable_odd_hosts":sum(d in (13,17) for d in O)})
assert len(uncut)==23
assert [len(x) for x in M]==[6,16]
out={"five_major_hosts":M[0],"six_major_hosts":M[1]}
print(json.dumps(out,indent=2,sort_keys=True))
if len(sys.argv)>2: assert json.loads((p/'bounds.json').read_text())==json.loads(json.dumps(out))
