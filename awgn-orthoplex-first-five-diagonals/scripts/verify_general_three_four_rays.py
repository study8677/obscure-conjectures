#!/usr/bin/env python3
"""Finite exact test of macro-pair lifting for three/four unbounded rays.

Uses rational unit paired sites with canonical axes; it tests exact convex
averages, lift uniqueness and counting, and the clipped-linear inequality.
Does not verify arbitrary moving axes, asymptotic profile transfer, or publication.
"""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from collections import Counter

from verify_general_bounded_fourth import configuration
from verify_planar_axis_certificate import dot


def representative_groups(case, centers):
    if case == "spanning":
        return [(0, 1, 2)] + [(i,) for i in range(3,len(centers))]
    if case == "degenerate":
        return [(0, 1, 2)] + [(i,) for i in range(3,len(centers))]
    return [(0,1),(2,3)] + [(i,) for i in range(4,len(centers))]


def test(case, k, q, rng):
    if case == "spanning":
        h = [(Q(q),Q(0)),(Q(-q),Q(2*q)),(Q(-q),Q(-2*q))]
        z = h+[(Q(0),Q(0))]*(k-1)
        raw = [(Q(2),Q(1),Q(1))]
    elif case == "degenerate":
        h = [(Q(q),Q(0)),(Q(-q),Q(0)),(Q(0),Q(2*q))]
        z = h+[(Q(0),Q(-rng.randrange(13),5)) for _ in range(k-1)]
        raw = [(Q(1),Q(1),Q(0))]
    else:
        z = [(Q(q),Q(0)),(Q(-q),Q(0)),(Q(0),Q(2*q)),(Q(0),Q(-2*q))]
        z += [(Q(0),Q(0))]*(k-2)
        raw = [(Q(1),Q(1)),(Q(1),Q(1))]
    T=q*q
    x,y,w = configuration(z,T)
    groups = representative_groups(case,w)
    assert len(groups) == k
    weights = []
    means = []
    for a,I in enumerate(groups):
        coeff = [Q(1)] if len(I)==1 else [c*(1+dot(z[i],z[i])/(4*T*T)) for c,i in zip(raw[a],I)]
        assert sum(coeff)>0 and all(c>=0 for c in coeff)
        prob = tuple(c/sum(coeff) for c in coeff)
        weights.append(prob)
        means.append(tuple(sum(c*w[i][d] for c,i in zip(prob,I)) for d in range(2)))
    chosen=[]
    for u,v in combinations(range(k),2):
        a,b = max(((i,j) for i in groups[u] for j in groups[v]),key=lambda e:dot(w[e[0]],w[e[1]]))
        target=dot(means[u],means[v])
        assert target >= 0 and dot(w[a],w[b]) >= target
        chosen.append((a,b))
    r=len(z)
    assert 2*len({tuple(sorted(e)) for e in chosen})==k*(k-1)
    full=8*sum(max(0,1+dot(w[i],w[j])) for i,j in combinations(range(r),2))
    full+=2*sum(max(0,1+T*T*sum(a*b for a,b in zip(u,v))) for u,v in zip(x,y))
    assert full >= 4*k*(k-1)


def main():
    rng, counts = Random(13581407), Counter()
    for case in ("spanning","degenerate","cross"):
        for k in range(3,19):
            for q in (2,7,23):
                for _ in range(3):
                    test(case,k,q,rng)
                    counts[case]+=1
    print("PASS exact macro lifts and energy:", ", ".join(f"{case} {counts[case]}" for case in sorted(counts)))


if __name__=="__main__":
    main()
