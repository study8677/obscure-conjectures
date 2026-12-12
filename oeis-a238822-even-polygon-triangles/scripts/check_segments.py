#!/usr/bin/env python3
"""Small-case geometric cross-check using actual endpoints, not the radius model.
Floating point is deliberately used only as a second diagnostic, not a proof.
"""
from itertools import combinations, product
from math import cos, sin, tau, dist
import argparse
from check_even_triangles import check

def cross(u,v):
    return u[0]*v[1]-u[1]*v[0]

def sub(u,v):
    return u[0]-v[0],u[1]-v[1]

def intersection(A,B,tol):
    p,q=A; r,s=B
    u=sub(q,p); v=sub(s,r); w=sub(r,p)
    d=cross(u,v)
    assert abs(d)>tol
    t=cross(w,v)/d
    h=cross(w,u)/d
    if -tol <= t <= 1+tol and -tol <= h <= 1+tol:
        return p[0]+t*u[0],p[1]+t*u[1]

def segments(n,tol):
    M=3*n
    vertices=[(cos(tau*i/M),sin(tau*i/M)) for i in range(M)]
    chords=[[] for _ in range(M)]
    for i,j in combinations(range(M),2):
        chords[(i+j)%M].append((vertices[i],vertices[j]))
    count=0
    for t in range(n):
        A,B,C=[chords[t+i*n] for i in range(3)]
        ab={(i,j):p for (i,a),(j,b) in product(enumerate(A),enumerate(B))
                if (p:=intersection(a,b,tol)) is not None}
        bc={(j,k):p for (j,b),(k,c) in product(enumerate(B),enumerate(C))
                if (p:=intersection(b,c,tol)) is not None}
        ca={(k,i):p for (k,c),(i,a) in product(enumerate(C),enumerate(A))
                if (p:=intersection(c,a,tol)) is not None}
        for (i,j),p in ab.items():
            for k in range(len(C)):
                q=bc.get((j,k));r=ca.get((k,i))
                if q is not None and r is not None and abs(cross(sub(q,p),sub(r,p)))>tol:
                    lengths=[dist(p,q),dist(q,r),dist(r,p)]
                    assert max(lengths)-min(lengths)<100*tol,(n,t,i,j,k)
                    count+=1
    return count

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--through',default=16,type=int)
    for n in range(2,p.parse_args().through+1,2):
        exact,_=check(n)
        expected=segments(n,1e-10)
        assert segments(n,1e-12)==expected==exact,(n,expected,exact)
        print(f'{n}: {expected}')
