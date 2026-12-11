#!/usr/bin/env python3
"""Exact rational replay of the two-macro guard-family balance.

Checks cancellation, strict positivity, normalization, factor-two bounds and
calibration on finite fixtures. Does not verify the AWGN theorem or score caps.
"""
from fractions import Fraction as F
from itertools import product

def add(*vectors):
    return tuple(map(sum, zip(*vectors)))

def scale(a, x):
    return tuple(a*v for v in x)

def mix(coeffs, vectors):
    return add(*(scale(a, v) for a, v in zip(coeffs, vectors)))

def solve(columns, rhs):
    n = len(rhs)
    M = [list(row)+[b] for row,b in zip(zip(*columns),rhs)]
    for i in range(n):
        k = next(k for k in range(i,n) if M[k][i])
        M[i], M[k] = M[k], M[i]
        M[i] = [z/M[i][i] for z in M[i]]
        for k in range(n):
            if k != i:
                M[k] = [a-M[k][i]*z for a,z in zip(M[k],M[i])]
    return [row[-1] for row in M]

def run(g, shift, selector, N):
    dim = g+3
    base = [tuple(F(i==j) for j in range(dim)) for i in range(dim)]
    Y = base[1:1+g]
    unit_a, unit_b = base[-2:]
    rat = F(shift+1, shift+2)
    desired = [F(i+1, 2+i+selector) for i in range(g)]
    w, u = F(1,N), F(1,N+shift)
    y = [F(1,N+2*i+selector) for i in range(g)]
    ra, rb = F(1,N**3), F(1,(N+shift)**3)
    pert = F(1,N**2)
    total = mix([rat]+desired, base[:g+1])
    AA = scale(1/w, add(scale(-1,total), scale(pert,add(unit_a,unit_b))))
    BB = scale(1/u, add(base[0],scale(pert,unit_a)))
    XA = [add(AA,scale(-1/ra,unit_a)),add(AA,scale(1/ra,unit_a))]
    XB = [add(BB,scale(-1/rb,unit_b)),add(BB,scale(1/rb,unit_b))]
    guards = [scale(1/a,v) for a,v in zip(y,Y)]
    r,*rest = solve([scale(u,BB),*Y,unit_a,unit_b],scale(-w,AA))
    rates, ga, gb = rest[:g], rest[-2], rest[-1]
    lam = 1/(1+u*r/w+sum(z*p/w for z,p in zip(y,rates)))
    mu = lam*u*r/w
    nu = [lam*z*p/w for z,p in zip(y,rates)]
    ta = [lam/2-lam*ra*ga/(2*w),lam/2+lam*ra*ga/(2*w)]
    tb = [mu/2-lam*rb*gb/(2*w),mu/2+lam*rb*gb/(2*w)]
    weights = ta+tb+nu
    gauge = w/lam
    assert sum(weights)==1 and all(x>0 for x in weights)
    assert all(lam/4<=x<=lam for x in ta) and all(mu/4<=x<=mu for x in tb)
    assert mix(weights,XA+XB+guards)==(0,)*dim
    assert gauge*mu/u==r==rat and all(gauge*x/z==p for x,z,p in zip(nu,y,rates))
    assert rates==desired
    # Uncentered calibration rows used for the limiting coordinate probes.
    rows = [[0,0,u/2,u/2]+[0]*g]
    rows += [[0]*4+[v if i==j else 0 for j,v in enumerate(y)] for i in range(g)]
    rows += [[0,ra,0,0]+[0]*g,[0,0,0,rb]+[0]*g]
    for row, ref in zip(rows,base):
        value = mix(row,XA+XB+guards)
        assert max(abs(x-z) for x,z in zip(value,ref)) <= F(2,N**2)
        assert all(abs(c/(gauge*x)) <= 12 for c,x in zip(row,weights))

if __name__ == '__main__':
    rows = list(product(range(1,8),range(1,6),range(1,5),range(11,34)))
    for args in rows:
        run(*args)
    print(f'{len(rows)} exact balance and calibration fixtures passed')
