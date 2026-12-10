#!/usr/bin/env python3
"""Exact finite checks of the signed mixing and singleton-row inequalities."""
from fractions import Fraction as F
from itertools import product

mix_cases = row_cases = 0
for length, B, K, a, b, sign in product((F(0),F(1,5),F(3),F(17)),
                                        (F(0),F(1,2),F(8)), (F(0),F(4)),
                                        (F(0),F(1,5),F(1,2)), (F(0),F(2,3)), (-1,0,1)):
    V=-length*B
    # Choose a feasible error on either side of the projected score.
    U=(V+sign*(a*K+b))/(1+sign*a)
    assert U<=K+b
    if U>K:
        continue
    E=K-U
    assert abs(U-V)<=a*E+b
    theta=1/(1+length); gamma=length/(1+length)
    assert 0<theta<=1 and 0<=gamma and theta+gamma==1
    assert all(theta*(-length*v)+gamma*v==0 for v in (F(-3,5),F(0),F(7)))
    assert theta*E<=2*(K+b)+2*gamma*B
    mix_cases += 1
    tau=F(1,3); H=2*B; L=2*(K+b)+1; N=F(2,7); s=F(1,11); D=B+K+1
    assert theta*E<=L+gamma*H
    for ga, gb, u in product((-1,0,1), repeat=3):
        gA=ga*(tau*E+N); gB=gb*L*H*s; axis=u*s*D
        assert abs((theta*gA+gamma*gB)*axis)<=(
            (tau*L+theta*N)*s*D+(tau*H+L*H*s)*s*gamma*D)
        row_cases += 1
print(f"PASS {mix_cases} exact convex cancellations and deficit bounds, {row_cases} signed singleton-row transfers")
