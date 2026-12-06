import json,sys
from pathlib import Path
from bipart_mask_lp import system
cases=[
 (9,3,[(i,9+j)for i in range(9)for j in range(3)]),
 (9,3,[(i,9+j)for i in range(7)for j in range(3)]+[(7,9),(8,9)]),
 (7,3,[(i,7+j)for i in range(7)for j in range(3)]),
 (9,3,[(i,9+j)for i in range(6)for j in range(3)]+[(6+j,9+j)for j in range(3)])
]
forms=list(map(json.loads,Path(sys.argv[1]).read_text().splitlines()))
for k,((p,q,I),(i,Y)) in enumerate(zip(cases,forms,strict=True)):
 assert i==k
 R=[[int(x in (u,v))for x in range(p+q)]for u,v in I]
 A,b,e,n,_=system(R,p,25,172)
 assert len(dict(Y))==len(Y)
 assert all(type(j)is int and type(y)is int and 0<=j<len(b) and (j<e or y>=0)for j,y in Y)
 assert sum(b[j]*y for j,y in Y)<0
 assert all(sum(A[j][v]*y for j,y in Y)>=0 for v in range(n))
print(len(forms),'exact small h25 separators')
