from itertools import combinations_with_replacement
from functools import lru_cache
from profiles import *
import json
from pathlib import Path
T=[(1,15,15),(3,27,45),(3,24,48)]
r,Q,means,P=profiles(T)
assert r==3
print(len(P),r,Q,means,flush=True)
@lru_cache(None)
def offset(i,j):
    t,p,G=P[i];u,q,H=P[j]
    return sum(F(x[2]*y[2],a+b)for x,y,(a,b,z)in zip(t,u,T))-p*q/Q
@lru_cache(None)
def dots(i,j):
    G,H=P[i][2],P[j][2]
    off=offset(i,j); mid=(-off).__floor__()
    return tuple(w for x in range(mid-3,mid+5) if (w:=x+off)**2<=G*H)
def extra(t):
    eta,rho,ss=t[0]
    r=-ss
    star=r*(r-1)
    out=[star,-star]
    for h,(eta,rho,s) in enumerate(t[1:],1):
        u,v,H=T[h];B=u+v
        K=int(eta+F(s*s,B));a=int(rho+F(u*s,B));bb=a-s
        assert a==rho+F(u*s,B)
        n=(K-a-bb)//2;m=(K-a+bb)//2
        if min(n,m)<0 or (h==2 and ((a<=1 and n) or (a>=2 and m))):return None
        out.append(K-a-F(bb*bb,v))
        if h==1:
            if a==0: R=3*m*(m+1)
            else:R=(a-1)*15*14+(15-n)*(14-n)+m*(m-1)+9*a*(a-1)
        else:
            if a==0:R=2*m*m
            if a==1:R=16*15+2*m*m
            if a==2:R=2*(16-n)*(15-n)+2*(8-n)
            if a==3:R=3*16*15+48
        out.append(R)
    return out
bounds=[2520,-2730,(27-1)*F(19,3),8748,6*23,8928]
features=[extra(t)for t,_,_ in P]
ledger={}
for line in Path('certificates/plane-dual.jsonl').read_text().splitlines():
    i,j,d,K,y=json.loads(line)
    key=(i,j,F(d),tuple(K))
    assert key not in ledger and all(type(x) is int for x in y)
    ledger[key]=y
anchors=wide=joint=remain=0
for i,j in combinations_with_replacement(range(len(P)),2):
    G,H=P[i][2],P[j][2]
    for d in dots(i,j):
        det=G*H-d*d
        if det<=0:continue
        anchors+=1
        V=[]
        for k,(_,_,W) in enumerate(P):
            for x in dots(i,k):
                for y in dots(j,k):
                    if H*x*x+G*y*y-2*d*x*y==W*det:
                        if features[k] is not None:V.append((k,x,y))
        b=[F(1)]+means+[F(0),F(0)]
        def row(v):
            k,x,y=v
            return [F(1)]+[z[1]for z in P[k][0]]+[x,y]
        if not V or not within([row(v)for v in V],b):continue
        wide+=1
        if (i,G,d) not in V or (j,d,H) not in V:continue
        ia,ja=V.index((i,G,d)),V.index((j,d,H))
        def compatible(a,b):
            k,x,y=a;l,z,w=b
            return ((H*x*z+G*y*w-d*(x*w+y*z))/det-offset(k,l)).denominator==1
        R=[v for l,v in enumerate(V)if l in (ia,ja) or compatible(v,V[ia]) and compatible(v,V[ja])]
        if not within([row(v)for v in R],b):continue
        g=[set()for _ in R]
        for k,l in combinations(range(len(R)),2):
            if compatible(R[k],R[l]):g[k].add(l);g[l].add(k)
        for K in cliques(g):
            rows=[row(R[k])for k in K]
            if within(rows,b) and consistent(rows,b):
                ex=[features[R[k][0]]for k in K]
                A=list(zip(*rows))+[tuple(-x for x in row)for row in zip(*ex)]
                B=[N*x for x in b]+[-x for x in bounds]
                y=ledger.pop((i,j,d,tuple(K)))
                assert len(y)==len(B) and min(y[len(b):])>=0
                assert sum(x*z for x,z in zip(y,B))<0
                assert all(sum(x*z for x,z in zip(y,col))>=0 for col in zip(*A))
                remain+=1

        joint+=1
assert not ledger and remain==109
print('anchors',anchors,'mean',wide,'anchor compatibility',joint,'exact dual rejections',remain)
print('No disconnected odd base with nine triples survives.')
