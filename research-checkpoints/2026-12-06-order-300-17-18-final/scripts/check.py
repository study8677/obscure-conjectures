from local import model
from pathlib import Path
import json,sys
p=Path(sys.argv[2])
records=Path(sys.argv[1]).read_text().splitlines()
C=list(map(json.loads,(p/'centers-complete-dual.jsonl').read_text().splitlines()))
assert len(records)==len(C)==7
assert [i for i,_ in C]==list(range(7))
for i,(line,(_,Y)) in enumerate(zip(records,C,strict=True)):
 c,n,*r=map(int,line.split())
 assert c==0 and len(r)==8*n
 G=[tuple(r[j:j+8])for j in range(0,len(r),8)]
 A,b,E,M=model(G)
 assert len(dict(Y))==len(Y)
 assert all(type(j)is int and type(v)is int and 0<=j<len(b) and (j<E or v>=0) for j,v in Y)
 assert sum(b[j]*v for j,v in Y)<0
 assert all(sum(A[j][k]*v for j,v in Y)>=0 for k in range(M))
print("All seven non-root-center configurations excluded by integer forms.")
