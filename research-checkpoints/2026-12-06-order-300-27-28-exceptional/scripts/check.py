from pathlib import Path
from collections import Counter
import sys,json
from local import model
from dedup import adj,color,iso

p=Path(sys.argv[3])
def read(l):
 i,n,*x=map(int,l.split());assert n in (24,27,28) and len(x)==8*n
 return i,n,[tuple(x[j:j+8]) for j in range(0,len(x),8)]
ref=[read(l[5:])for l in (p/'e8.unique').read_text().splitlines()]
assert len(ref)==3 and sorted(n for _,n,g in ref)==[24,27,28]
C=list(map(json.loads,(p/"dual.jsonl").read_text().splitlines()))
assert [i for i,_ in C]==list(range(len(ref)))
R=[]
for (_,n,g),(i,Y) in zip(ref,C,strict=True):
 A,b,E,M=model(g)
 assert len(dict(Y))==len(Y)
 assert all(type(j)is int and type(y)is int and 0<=j<len(b) and (j<E or y>=0)for j,y in Y)
 assert sum(b[j]*y for j,y in Y)<0
 assert all(sum(A[j][t]*y for j,y in Y)>=0 for t in range(M))
 B=adj(g);k,c=color(B);R.append((n,B,k,c))
def verify(l):
 i,n,g=read(l);A=adj(g);k,c=color(A)
 m=[j for j,(u,B,z,d) in enumerate(R)if n==u and z==k and iso(A,B,c,d)]
 assert len(m)==1
 return i,n
N=Counter(verify(l[5:])[1]for l in Path(sys.argv[1]).read_text().splitlines()if l.startswith("COMP "))
M=Counter(verify(l)for l in Path(sys.argv[2]).read_text().splitlines())
assert N=={24:1,27:1}
assert M=={(0,24):356,(0,27):12,(0,28):905,(2,24):35,(2,27):1}
print("Two E7 and 1309 E8 configurations reduce to three graphs, all excluded by exact integer forms.")
