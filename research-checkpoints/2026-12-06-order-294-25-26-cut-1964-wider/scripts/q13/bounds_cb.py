from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,product
from collections import Counter
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def roots():
    for i,j in combinations(range(8),2):
        for a,b in product((-2,2),repeat=2):
            v=[0]*8;v[i]=a;v[j]=b
            yield tuple(v)
    for v in product((-1,1),repeat=8):
        if sum(x<0 for x in v)%2==0:yield v
def rref(a,n):
    M=[list(map(F,r))for r in a];p=0
    for j in range(n):
        i=next((k for k in range(p,len(M))if M[k][j]),None)
        if i is None:continue
        M[i],M[p]=M[p],M[i];v=M[p][j]
        M[p]=[x/v for x in M[p]]
        for i in range(len(M)):
            if i==p or not M[i][j]:continue
            t=M[i][j]
            M[i]=[x-t*y for x,y in zip(M[i],M[p])]
        p+=1
    return p,M
W=(2,2,0,0,0,0,0,0);a=(0,0,2,2,0,0,0,0)
E=[v for v in roots()if dot(v,W)==0]
V=[v for v in E if dot(v,a)==4]
pairs=[(v,tuple(x-y for x,y in zip(a,v))) for v in V if v<tuple(x-y for x,y in zip(a,v))]
assert len(E)==126 and len(pairs)==16
def profiles(P):
 U=[tuple(2*x-y for x,y in zip(p[0],a))for p in P]
 B=[]
 for u in U:
  if rref(B+[u],8)[0]>len(B):B.append(u)
 n=len(B)
 G=[tuple(dot(u,v)for v in B)for u in B]
 Q=[]
 for s in product((-2,2),repeat=n):
  _,M=rref([r+(t,)for r,t in zip(G,s)],n)
  y=tuple(sum(row[-1]*u[j]for row,u in zip(M,B))for j in range(8))
  d=[dot(u,y)for u in U]
  eta=F(1,2)+dot(y,y)
  if eta<=3 and all(abs(z)==2 for z in d):
   Q.append((sum(1<<i for i,z in enumerate(d)if z<0),y,3-eta))
 return Q

def bounds(m,skip,callback=None):
 P=[p for i,p in enumerate(pairs)if not skip>>i&1];K=26-m
 Q=profiles(P);full=(1<<m)-1
 base=[sum(1<<j for j in range(m)if j!=i and dot(p[0],P[j][0])==4)for i,p in enumerate(P)]
 S=Counter();fc=0
 for mask in range(1<<m):
    nbh=[p^((full^mask)if mask>>i&1 else mask)for i,p in enumerate(base)]
    degree=[n.bit_count()for n in nbh];T=sum(degree)//2
    need=2*(226-K//2-T)-16*K
    if T<226-K//2-16*K:continue
    L=[]
    for i,(s,y,rr)in enumerate(Q):
     v=full^(mask^s);r=v.bit_count()
     if r>16 or any((v&n).bit_count()+1>(16 if v>>j&1 else 14) for j,n in enumerate(nbh)):continue
     cap=min(K,1 if r+1>14 else K,int(F(2)/(2-rr))if rr<2 else K)
     L.append((i,v,r,cap))
    ub=sum(sorted([r for i,v,r,c in L for _ in range(c)],reverse=True)[:K])
    S['stars']+=1
    if ub<need:
     S['occupancy']+=1;continue
    if callback:callback(P,mask)
    S[T,ub,need]+=1
    fc+=1
 print(m,skip,'profiles',len(Q),'stars',S['stars'],'left',fc,flush=True)
 return S,fc
