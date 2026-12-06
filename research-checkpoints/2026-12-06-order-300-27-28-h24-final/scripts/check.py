from pathlib import Path
from collections import Counter
import sys,json
from model import model
from dedup import adj,color,iso

p=Path(sys.argv[3])
def read(l):
 _,n,*x=map(int,l.split())
 assert n==24 and len(x)==8*n
 return [tuple(x[j:j+8]) for j in range(0,len(x),8)]

rows=[read(l[5:])for l in Path(sys.argv[1]).read_text().splitlines()if l.startswith("COMP ")]
assert len(rows)==1
G=rows[0]
A,b,E,M=model(G)
C=list(map(json.loads,(p/"dual.jsonl").read_text().splitlines()))
assert len(C)==1 and C[0][0]==0
Y=C[0][1]
assert len(dict(Y))==len(Y)
assert all(type(i)is int and type(y)is int and 0<=i<len(b) and (i<E or y>=0)for i,y in Y)
assert sum(b[i]*y for i,y in Y)<0
assert all(sum(A[i][j]*y for i,y in Y)>=0 for j in range(M))
B=adj(G);z,d=color(B);N=Counter()
for l in Path(sys.argv[2]).read_text().splitlines():
 t=int(l.split()[0]);H=adj(read(l));u,c=color(H)
 assert u==z and iso(H,B,c,d)
 N[t]+=1
assert N=={0:356,2:35}
print("The E7 form excludes its unique candidate graph, and all 391 E8 configurations are isomorphic to it.")
