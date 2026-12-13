#!/usr/bin/env python3
"""Exact rational checks matching the formal dyadic 4m/2^m rate bound."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from json import dumps

counts = dict(eligible_scales=0, threshold_scales=0, active_bounds=0,
              inactive_shape_bounds=0, aggregate_surrogates=0,
              cube_power_bounds=0, single_term_two_power=0)
for m in range(10,129):
    assert m*m*m<=2**m
    counts["cube_power_bounds"]+=1
for m in range(65):
    assert Q((2*m)**m,factorial(m))>=2**m
    counts["single_term_two_power"]+=1
for k,g in product((1,3,4,8,15), (1,2,4,9,21,37)):
    for m in (10,12,14,18,22,26,30,256*g+16,256*g+17):
        d=2**m; a=Q(4*m,d); p,f=g*a*a,(g-1)*a*a
        tail=m>=256*g+16
        small=a<=Q(1,64) and g*a<=Q(1,16)
        if tail: assert small
        if not small: continue
        active=4*p/(1+p)**2
        rest=[(-1+6*p-p*p)/(1+p)**2,
              (-2*a*(1-f)+4*(g-1)*a*a)/((1+p)*(1+f))]
        if g>=2: rest.append((-4*a*(1-f)+4*(g-2)*a*a)/(1+f)**2)
        for s in (Q(d),Q(3*d,2),Q(2*d)-Q(1,d)):
            assert d<=s<2*d and s*a/2>=2*m
            z=s*4*g*a*a
            if tail:
                assert z<=Q(1,2)
                counts["threshold_scales"]+=1
            if z>Q(1,2): continue
            counts["eligible_scales"]+=1
            assert 0<=s*active<=z and 2*z<=Q(512*g*m*m,s)
            counts["active_bounds"]+=1
            for v in rest:
                assert v<=-a/2 and s*v<=-2*m
                counts["inactive_shape_bounds"]+=1
            K=4*k*(k-1); M=2*k+g
            assert K*(1+2*z)+Q(M*M,d)<=K+Q(512*g*K*m*m+2*M*M,s)
            counts["aggregate_surrogates"]+=1
print(dumps({"status":"PASS",**counts},sort_keys=True))
