from itertools import product
from math import isqrt
from root_data import root_data,dot,matvec
A,s,H,R=root_data(7)
k0=(0,0,0,0,0,1,0)
T=[r for r in R if dot(r,k0)==1]
starts=[k for k in product(*(range(1+isqrt(3*s//H[j][j])) for j in range(7)))if dot(k,matvec(H,k))<=3*s]
pts=set(starts);q=starts[:]
while q:
    k=q.pop()
    for j in range(7):
        u=tuple(x-k[j]*A[i][j] for i,x in enumerate(k))
        if u not in pts:
            pts.add(u);q.append(u)
assert sorted({dot(k,matvec(H,k)) for k in pts})==[0,3,4]
assert len(pts)==183
assert sum(dot(k,matvec(H,k))==3 for k in pts)==56 and sum(dot(k,matvec(H,k))==4 for k in pts)==126
adj=[sum(1<<i for i,y in enumerate(T) if dot(x,matvec(A,y))==1) for x in T]
types=[]
for k in sorted(pts):
    if not any(k):continue
    v=[dot(r,k)for r in T]
    bad=sum(1<<i for i,x in enumerate(v) if x not in (0,1))
    yes=sum(1<<i for i,x in enumerate(v) if x==1)
    types.append((bad,yes,4 if dot(k,matvec(H,k))==3 else 2,k))
if __name__=='__main__':
    print(len(T))
    print(*adj,sep="\n")
    print(len(types))
    for bad,yes,cap,k in types: print(bad,yes,cap)
