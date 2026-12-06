from pathlib import Path
from collections import Counter
import sys
from dedup import adj,color,iso

def read(l):
 n,k,*r=map(int,l.split());assert len(r)==8*k
 A=adj([r[j:j+8]for j in range(0,len(r),8)])
 c,d=color(A)
 return n,k,A,c,d

base=[read(l[5:])[1:]for l in Path(sys.argv[1]).read_text().splitlines()]
assert len(base)==2 and sorted(n for n,*_ in base)==[24,27]
C=Counter()
for l in Path(sys.argv[2]).read_text().splitlines():
 i,n,A,c,d=read(l)
 assert 0<=i<7
 matches=[j for j,(m,B,e,f) in enumerate(base)if n==m and c==e and iso(A,B,d,f)]
 assert len(matches)==1
 C[i,n]+=1
assert C=={(0,24):356,(0,27):12,(2,24):35,(2,27):1}
print("All 404 rooted configurations are isomorphic to one of the two excluded E7 census graphs.")
