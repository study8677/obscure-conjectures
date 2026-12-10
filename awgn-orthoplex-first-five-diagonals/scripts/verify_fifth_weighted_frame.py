#!/usr/bin/env python3
"""Verify exact weighted frame inequalities on rational unit blocks.
These two-block samples do not prove the mixed-scale energy bounds.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

def dot(a, b):
    return sum((x*y for x,y in zip(a,b)), Q(0))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def mix(vs,c):
    return tuple(dot(v,c) for v in zip(*vs))

def ortho(a):
    v, coeff = [], []
    for i,row in enumerate(a):
        x = row
        c = tuple(Q(j==i) for j in range(len(a)))
        for z,y in zip(v,coeff):
            t = dot(x,z)/dot(z,z)
            x = sub(x,tuple(t*g for g in z))
            c = sub(c,tuple(t*g for g in y))
        if not dot(x,x):
            return [],[]
        assert mix(a,c)==x
        assert all(dot(z,x)==0 for z in v)
        v.append(x)
        coeff.append(c)
    return v,coeff

def unit(rng,d):
    q = tuple(Q(rng.randrange(-9,10),rng.randrange(1,7)) for _ in range(d-1))
    s = dot(q,q)
    return ((1-s)/(1+s),) + tuple(2*x/(1+s) for x in q)

def main():
    rng = Random(70629317)
    configs = tests = 0
    for d,a,b in product(range(3,8),(2,3),(2,3)):
        for _ in range(36):
            x = [unit(rng,d) for _ in range(a)]
            y = [unit(rng,d) for _ in range(b)]
            assert all(dot(v,v)==1 for v in x+y)
            U,C = ortho([sub(v,x[0]) for v in x[1:]])
            W,F = ortho([sub(v,y[0]) for v in y[1:]])
            if not U or not W:
                continue
            pp = [rng.randrange(1,10) for _ in x]
            qq = [rng.randrange(1,10) for _ in y]
            p = [Q(v,sum(pp)) for v in pp]
            q = [Q(v,sum(qq)) for v in qq]
            s = Q(rng.randrange(1,40),rng.randrange(1,10))
            tau = min(v*w for v in p for w in q)
            K = max(s*dot(v,w) for v in x for w in y)
            xx,yy = mix(x,p),mix(y,q)
            E = K-s*dot(xx,yy)
            assert E>=0
            for u,c in zip(U,C):
                L = sum(map(abs,c))
                assert abs(s*dot(u,yy)) <= L*E/tau
                tests += 1
                for w,f in zip(W,F):
                    assert abs(s*dot(u,w)) <= 2*L*sum(map(abs,f))*E/tau
                    tests += 1
            configs += 1
    print(f"PASS {configs} rational unit-block configurations, {tests} exact frame-score inequalities")

if __name__=="__main__":
    main()
