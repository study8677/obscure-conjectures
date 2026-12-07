#!/usr/bin/env python3
"""Replay integer-gauge propagation and balanced trace bounds."""
from fractions import Fraction
for v in range(17,80):
    q=6
    for _ in range(3):
        q=min(q,(3+Fraction(q*q,v)).__floor__())
    assert q<=3
for M,g in [(35,7),(39,6)]:
    records={}
    for a in range(9,2*325//M+1):
        for p in (0,1):
            k=3-p
            feasible=[]
            for m in range(2*a-1,a*a+1):
                if m%2 != a*p%2:
                    continue
                lhs=325*(2*m*k+(2*a-k)*a*M)
                rhs=650*a*(9*(2*a-1)+(M-14)*g)+(M-9)*a*a*M
                if lhs<=rhs:
                    feasible.append(m)
            records[a,p]=max(feasible,default=None)
    if M==35:
        assert [records[10,1],records[11,0],records[11,1]]==[84,68,None]
        assert all(records[a,p] is None for a in range(12,19) for p in (0,1))
    else:
        assert [records[9,1],records[10,0],records[10,1]]==[31,24,None]
        assert all(records[a,p] is None for a in range(11,17) for p in (0,1))
    print(f"{M=} balanced_caps={records}")
for L,H,nlo,nhi,roots,expected in [
    (32,33,171,154,(5,26,35),(7,64,253)),
    (36,37,241,84,(5,30,39),(6,72,246))]:
    total=L*nlo+H*nhi
    square=(L*L+L)*nlo+(H*H+H)*nhi
    got=[]
    for i in range(325):
        for j in range(325-i):
            k=324-i-j
            mult=(i,j,k)
            if sum(r*c for r,c in zip(roots,mult))==total and sum(r*r*c for r,c in zip(roots,mult))==square:
                got.append(mult)
    assert got==[expected]
    print(f"{L=} positive_laplacian_multiplicities={expected}")
