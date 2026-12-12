#!/usr/bin/env python3
"""Compute/check the small lookup tables for residual cyclotomic orders 6 and 30."""
from collections import Counter
from itertools import product
from sympy import Poly, Symbol, cyclotomic_poly
x=Symbol('x')
def packed(m):
    phi=Poly(cyclotomic_poly(m,x),x)
    return [sum(int(Poly(x**j,x).rem(phi).nth(i))*128**i for i in range(phi.degree())) for j in range(m)]
def orbit(l,m,step):
    c=Counter(l)
    return all(c[i]==c[(i+step)%m] for i in range(m))
def exceptional(m,l):
    E=[5,6,12,18,24,25]
    return m==30 and any(Counter(l)==Counter((a+h)%m for a in E) for h in (0,15))
for m in (6,30):
    T=packed(m)
    for a,b in product(range(m),repeat=2):
        assert (T[a]+T[b]==0) == (b==(a+m//2)%m)
    for a,b,c in product(range(m),repeat=3):
        assert (T[a]+T[b]+T[c]==0) == orbit([a,b,c],m,m//3)
    for shift in (0,1):
        z=0; shapes=Counter()
        for a,b,c in product(range(m),repeat=3):
            L=[j for i in (a,b,c) for j in (i,(-i-shift)%m)]
            vanish=sum(T[j] for j in L)==0
            pair=orbit(L,m,m//2); trio=orbit(L,m,m//3); exc=shift==0 and exceptional(m,L)
            assert vanish==(pair or trio or exc),(m,shift,L,vanish,pair,trio,exc)
            if vanish:
                z+=1;shapes[(pair,trio,exc)]+=1
        print(m,shift,z,sorted(shapes.items()))
    print('TABLE',m,T)
