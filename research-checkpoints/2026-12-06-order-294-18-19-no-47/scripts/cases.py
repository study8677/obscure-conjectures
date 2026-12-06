from itertools import combinations,permutations
from collections import Counter
from functools import lru_cache

def degmult(n,E,d):
    X=[0]*len(E)
    last=[max((j for j,e in enumerate(E)if i in e),default=-1)for i in range(n)]
    def rec(i):
        if i==len(E):
            if not any(d):yield tuple(X)
            return
        u,v=E[i]
        hi=min(d[u],d[v])
        lo=max(0,d[u]if last[u]==i else 0,d[v]if last[v]==i else 0)
        for s in range(lo,hi+1):
            d[u]-=s;d[v]-=s;X[i]=s
            yield from rec(i+1)
            d[u]+=s;d[v]+=s
    yield from rec(0)

def comp(k,n):
    if n==0:
        if k==0:yield ()
        return
    for x in range(k+1):
        for c in comp(k-x,n-1):yield (x,)+c

@lru_cache(None)
def cases():
 out=[]
 for u in (4,6):
  E=list(combinations(range(u),2))
  for b in range(1,u+1):
   W=(7,)*b+(5,)*(u-b)
   D2=list(combinations(range(b),2))
   perms=[p+q for p in permutations(range(b))for q in permutations(range(b,u))]
   maps=[[E.index(tuple(sorted((p[i],p[j]))))for i,j in E]for p in perms]
   for A in range(1,17-u):
    H=sum(W)
    B=(H-4*A)//2
    if B<0 or not (11<=u+A+B<=16)or A+B<7:continue
    S=set()
    for M in comp(B,len(D2)):
     residual=[sum(t for t,I in zip(M,D2)if i in I)for i in range(u)]
     d=[A-w+t for w,t in zip(W,residual)]
     if min(d)<0:continue
     P=[M[D2.index(e)]if e in D2 else 0 for e in E]
     if u==4:
        if any(d):continue
        q=tuple(min(tuple(P[i]for i in pm)for pm in maps))
        Q=[(15,A)]+[(sum(1<<i for i in e),t)for e,t in zip(E,q)if t]
        S.add(tuple(sorted(Q)))
     else:
        assert u==6
        for T in degmult(u,E,d):
         Z=min(tuple((P[i],T[i])for i in pm)for pm in maps)
         Q=[(sum(1<<i for i in e),p)for e,(p,t)in zip(E,Z)if p]
         Q += [(63^sum(1<<i for i in e),t)for e,(p,t)in zip(E,Z)if t]
         S.add(tuple(sorted(Q)))
    for Q in sorted(S):
     assert all(sum(t for m,t in Q if m>>i&1)==w for i,w in enumerate(W))
     # Keep only connected bases (otherwise process their components on their own).
     seen=1
     while True:
      new=seen
      for m,t in Q:
       if m&seen:new|=m
      if new==seen:break
      seen=new
     if seen==(1<<u)-1:out.append((W,Q))
 return out
if __name__=='__main__':
 print(len(cases()),Counter(map(lambda x:len(x[0]),cases())))
