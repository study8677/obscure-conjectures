#!/usr/bin/env python3
"""Exact finite replays of the planar deletion lemma; not a general proof."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def add(a,b,c=1): return (a[0]+c*b[0],a[1]+c*b[1])
def edges(I): return list(combinations(sorted(I),2))

def positive_support(z,I):
    for i in I:
        if z[i]==(0,0):
            return [(i,1)]
    for i,j in edges(I):
        if det(z[i],z[j])==0 and dot(z[i],z[j])<0:
            axis=0 if z[i][0] else 1
            return [(i,abs(z[j][axis])),(j,abs(z[i][axis]))]
    for i,j,k in combinations(sorted(I),3):
        a,b,c=det(z[j],z[k]),det(z[k],z[i]),det(z[i],z[j])
        if min(a,b,c)>0 or max(a,b,c)<0:
            return [(i,abs(a)),(j,abs(b)),(k,abs(c))]
    return None

def separation(z,I):
    endpoints=[z[i] for i in I]
    for i,j in edges(I):
        a=z[i];d=add(z[j],a,-1);den=dot(d,d)
        if den:
            w=-Q(dot(a,d),den)
            if 0<w<1:
                endpoints.append(add(a,d,w))
    u=min(endpoints,key=lambda z:dot(z,z))
    assert dot(u,u)>0 and all(dot(u,z[i])>=dot(u,u) for i in I)
    return u

def select(z,I,counts):
    r=len(I); k=(r-2)*(r-3)//2
    if r==3:
        return []
    supp=positive_support(z,I)
    if supp is not None:
        p=set(i for i,w in supp)
        assert all(w>0 for i,w in supp)
        assert all(sum(w*z[i][axis] for i,w in supp)==0 for axis in (0,1))
        while len(p)<3:
            p.add(min(I-p))
        j=max((i for i,w in supp),key=lambda i:sum(dot(z[i],z[t]) for t in I-p))
        lift=[tuple(sorted((j,i))) for i in I-p]
        assert sum(dot(z[i],z[j]) for i,j in lift)>=0 and len(lift)==r-3
        counts[len(supp)-1]+=1
        return select(z,I-{j},counts)+lift
    counts[3]+=1
    u=separation(z,I);h={i:det(u,z[i]) for i in I}
    P={i for i in I if h[i]>=0};N=I-P
    full=edges(P)+edges(N)
    if P and N:
        a=max(P,key=lambda i:h[i]);b=min(N,key=lambda i:h[i])
        full += [tuple(sorted((i,j))) for i in P-{a} for j in N-{b}]
    assert len(full)>=k and sum(h[i]*h[j] for i,j in full)>=0
    return sorted(full,key=lambda e:dot(z[e[0]],z[e[1]]),reverse=True)[:k]

def main():
    R=Random(405062)
    count=[0]*4
    tests=[[p for p in s] for s in combinations(list(product((-1,0,1),repeat=2)),6)]
    for n in range(3,17):
        for _ in range(180):
            samples=[(R.randrange(-16,17),R.randrange(-16,17)) for _ in range(n)]
            tests.append(samples)
            tests.append([(x+20,y) for (x,y) in samples])
    for z in tests:
        n=len(z);P=select(z,set(range(n)),count)
        assert len(set(P))==len(P)==(n-2)*(n-3)//2
        assert all(i<j for i,j in P)
        assert sum(dot(z[i],z[j]) for i,j in P)>=0
    print(f"PASS {len(tests)} exact planar input tuples at sizes 3--16")
    print(f"PASS recursive case counts: zero-supported {count[0]}, opposite-pair {count[1]}, triangle {count[2]}, separated {count[3]}")

if __name__=='__main__':
    main()
