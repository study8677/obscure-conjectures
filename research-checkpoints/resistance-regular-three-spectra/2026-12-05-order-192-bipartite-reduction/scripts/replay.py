#!/usr/bin/env python3
"""Exact finite pieces of the bipartite-base reduction."""
import json
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path

def ip(a,b): return sum(x*y for x,y in zip(a,b))
def matmul(A,B): return [[ip(a,b) for b in zip(*B)] for a in A]
def inv(G):
    n=len(G)
    M=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(G)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i])
        M[i],M[j]=M[j],M[i]
        k=M[i][i];M[i]=[x/k for x in M[i]]
        for j in range(n):
            if j!=i:
                k=M[j][i];M[j]=[x-k*y for x,y in zip(M[j],M[i])]
    return [row[n:] for row in M]
def exceptional():
    ans=[]
    for n,arms in [(6,(2,2,1)),(7,(2,3,1))]:
        G=[[2*int(i==j) for j in range(n)] for i in range(n)]
        end=1
        for arm in arms:
            k=0
            for _ in range(arm):
                G[k][end]=G[end][k]=-1;k=end;end+=1
        G1=inv(G)
        R={tuple(int(i==j) for j in range(n)) for i in range(n)}
        pending=list(R)
        for v in pending:
            for i in range(n):
                t=list(v);t[i]-=ip(v,G[i]);t=tuple(t)
                if t not in R:R.add(t);pending.append(t)
        assert len(R)=={6:72,7:126}[n]
        bound=F(42+(34*n)//4,32)
        for q in product(range(3),repeat=n):
            w=[ip(row,q) for row in G1]
            u=ip(w,q)
            if not 0<u<=bound: continue
            S=sorted(v for v in R if ip(q,v)==1)
            assert S
            maxdegree=max(sum(ip(a,[ip(t,b) for t in G])==1 for b in S) for a in S)
            if maxdegree>=20:
                assert n==7 and u==2 and len(S)==32
                partners=[tuple(x-y for x,y in zip(w,a)) for a in S]
                assert all(b in S and b!=a and ip(a,[ip(t,b) for t in G])==-1
                           for a,b in zip(S,partners))
                assert len(S)//2<21
            ans.append([n,list(q),str(u),len(S),maxdegree])
    assert len(ans)==5
    R=[]
    for i,j in combinations(range(8),2):
        for a,b in product((-2,2),repeat=2):
            t=[0]*8;t[i]=a;t[j]=b;R.append(t)
    R.extend(list(v) for v in product((-1,1),repeat=8) if sum(x==-1 for x in v)%2==0)
    assert len(R)==240
    C=[2,2,0,0,0,0,0,0]
    S=[v for v in R if ip(v,C)==4]
    assert len(S)==56
    for r in S:
        s=[c-v for c,v in zip(C,r)]
        assert s in S and ip(r,s)==-4
    Y=[[2*x-c for x,c in zip(r,C)] for r in S]
    Q=matmul(list(zip(*Y)),Y)
    assert Q==[[192*int(i==j)-24*C[i]*C[j] for j in range(8)] for i in range(8)]
    return ans,Q

def ordinary():
    big=[]
    for l in range(11):
        best=max(comb(a-1,2)+comb(b-1,2)+min(a-1,b-1)+(16-a)*(a-1)+
                 (16-b)*(b-1)+3*l+comb(l,2)
                 for a in range(1,17) for b in range(1,17) if a+b==32-l)
        assert best<309-l
        big.append(best)
    small=[]
    for n in range(12,17):
        Pmax=max(p for p in range(n+1) if (2*p-n-4)**2<=(24-n)*(16-n))
        for a in range(1,n):
            for b in range(a,n):
                l=32-a-b
                if not 0<=l<=10: continue
                for g in range(max(0,a+b-n),a):
                    cat=(g,a-1-g,b-1-g,n-a-b+g)
                    maxm=None
                    for P in range(2,Pmax+1):
                        q0=n-P
                        dm=(max(2,22-a-q0),max(1,22-a-q0),
                            max(1,22-b-q0),max(0,23-n-q0))
                        for c,i,j in product(*(range(x+1) for x in cat[:3])):
                            k=P-2-c-i-j
                            if not 0<=k<=cat[3]:continue
                            M=2*c+i+j
                            if 2+M+ip((c,i,j,k),dm)>56:continue
                            if (22-a>P and (cat[0]>c or cat[1]>i)) or (22-b>P and (cat[0]>c or cat[2]>j)):continue
                            maxm=max(M,-1 if maxm is None else maxm)
                    m=None
                    for h in range(l+1):
                        if h and maxm is None:continue
                        for ca in range(l-h+1):
                            cb=l-h-ca
                            if (a>Pmax and 2*ca+h>2*(16-a)) or (b>Pmax and 2*cb+h>2*(16-b)):continue
                            val=comb(a-1,2)+comb(b-1,2)+g+comb(l,2)+ca*(a+2)+cb*(b+2)+h*(maxm or 0)
                            m=max(val,-1 if m is None else m)
                    assert m is None or m<309-l
                    small.append([n,a,b,g,l,Pmax,maxm,m])
    zero=[comb(a-1,2)+comb(31-a,2) for a in range(1,32)]
    assert 309 not in zero
    return big,small,zero

def compute():
    centers,Q=exceptional()
    big,small,zero=ordinary()
    return dict(centers=centers,e8_quadrupled_centered_frame=Q,
                nonbipartite_large_upper_by_ell=big,nonbipartite_small=small,bipartite_zero=zero)

if __name__=='__main__':
    import sys
    o=compute()
    if sys.argv[1:]==['--emit']: print(json.dumps(o,separators=(',',':')))
    else:
        p=Path(__file__).resolve().parents[1]/'certificates'/'exact.json'
        if o!=json.loads(p.read_text()):raise SystemExit('certificate mismatch')
        print('Five E6/E7 centers, E8 frame, eleven large and',
              len(o['nonbipartite_small']),'small nonbipartite bounds; bipartite zero-low excluded.')
