#!/usr/bin/env python3
"""Independent exact checks of finite supporting identities (not the asymptotic proof)."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random

def keep(values):
    pos, neg = [], []
    for i, v in enumerate(values):
        (pos if v >= 0 else neg).append(i)
    keep = set(combinations(pos, 2)) | set(combinations(neg, 2))
    if not (pos and neg):
        return keep
    hi, lo = max(pos, key=lambda i: values[i]), min(neg, key=lambda i: values[i])
    cap = {}
    for i in pos:
        for j in neg:
            if i != hi and j != lo:
                k = tuple(sorted((i, j)))
                keep.add(k)
                cap[k] = (i, j, hi, lo)
    # Verify each selected absolute cross product squared has the stated
    # upper bound by a product of two distinct within-sign products.
    for i, j, hi, lo in cap.values():
        assert (values[i] * values[j]) ** 2 <= (
            values[i] * values[hi] * values[j] * values[lo]
        )
    assert len(keep) == comb(len(values)-1, 2)
    return keep

def scalar(values):
    ks = keep(values)
    assert len(ks) >= comb(len(values)-1, 2)
    assert sum(values[i]*values[j] for i, j in ks) >= 0

def entropy_caps(blocks):
    pairs = list(combinations(blocks, 2))
    weights = [a*b/len(pairs) for left, right in pairs for a in left for b in right]
    assert sum(weights) == 1
    assert min(weights) > 0 and max(weights) <= Q(1, 4*len(pairs))

def inv(M):
    d = len(M)
    X = [[Q(v) for v in row] + [Q(int(i == j)) for j in range(d)] for i,row in enumerate(M)]
    for k in range(d):
        i = next(i for i in range(k,d) if X[i][k])
        X[k], X[i] = X[i], X[k]
        a = X[k][k]
        X[k] = [u/a for u in X[k]]
        for i in range(d):
            if i == k: continue
            a = X[i][k]
            X[i] = [x-a*y for x,y in zip(X[i],X[k],strict=True)]
    return [row[d:] for row in X]

def upper(k, s, scale):
    # Algebraically convenient alternate sequence: t=m³, q=1/m².
    t, q = scale**3, Q(1, scale**2)
    R = [[Q(1) if i == j else -q for j in range(s)] for i in range(s)]
    assert 1-(s-1)*q > 0 and 1+q > 0
    H = inv(R)
    A = [-q*sum(row) for row in H]
    assert all(sum(x*y for x,y in zip(row,A,strict=True)) == -q for row in R)
    p = sum(a*b*R[i][j] for i,a in enumerate(A) for j,b in enumerate(A))
    assert p == s*q*q/(1-(s-1)*q) and p < 1
    # Symbolic Gram construction, checked with independent product arithmetic.
    M = 2*k+s
    I = [(a,c) for a in range(k) for c in (-1,+1)]
    I += [(k+j,0) for j in range(s)]
    assert len(I) == M
    counts = Counter()
    for i, (a, sig) in enumerate(I):
        for j, (b, tau) in enumerate(I):
            if i == j: continue
            if a < k and b < k: dot = p + ((1-p)*sig*tau if a==b else 0)
            elif a >= k and b >= k: dot = R[a-k][b-k]
            else: dot = -q
            counts[dot] += 1
    assert counts[p] == 4*k*(k-1)
    assert counts[-1+2*p] == 2*k
    assert counts[-q] == 4*k*s+s*(s-1)
    assert t*q == scale
    assert t*p <= Q(2*s, scale)

def main():
    num = 0
    for n in range(2,7):
        for v in product(range(-3,4), repeat=n):
            scalar(v); num += 1
    rng = Random(20261210)
    for _ in range(8000):
        r = rng.randint(4,22)
        v = [Q(rng.randint(-40,40), rng.randint(1,21)) for _ in range(r)]
        scalar(v); num += 1
    e = 0
    for k in range(3,20):
        for _ in range(20):
            blocks=[]
            for j in range(k):
                u = rng.randrange(2,9)
                a = [rng.randrange(1,101) for _ in range(u)]
                b = [Q(a[i]+a[(i-1)%u],2*sum(a)) for i in range(u)]
                assert sum(b)==1 and max(b)<=Q(1,2)
                blocks.append(b)
            entropy_caps(blocks); e += 1
    q = 0
    for k,s,m in product(range(3,19), (1,2,3), (10,19,73,431)):
        upper(k,s,m); q += 1
    print(f"PASS {num} exact scalar-selection cases, {e} exact limiting weight-cap cases, {q} exact upper Gram cases")
if __name__=='__main__': main()
