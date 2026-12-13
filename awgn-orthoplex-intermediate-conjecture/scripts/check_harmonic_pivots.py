#!/usr/bin/env python3
"""Replay finite exact harmonic mass and centered coefficient identities."""
import itertools
import json
from fractions import Fraction as Q


def require(ok):
    if not ok:
        raise ValueError("harmonic pivot identity failure")


scales = [Q(1, 128), Q(1), Q(7), Q(10**5)]
mass_cases = pivot_cases = perturb_cases = 0
for n in (2, 3, 4, 5):
    for weights in itertools.product((1, 2, 5), repeat=n):
        ell = [Q(w, sum(weights)) for w in weights]
        for z in range(len(scales)):
            lengths = [scales[(z + i) % len(scales)] * (i+1) for i in range(n)]
            ratios = [w/l for w,l in zip(ell,lengths)]
            J = 1/sum(ratios)
            mass = [J*t for t in ratios]
            require(min(mass)>0 and sum(mass)==1)
            require([q*l for q,l in zip(mass,lengths)] == [J*w for w in ell])
            mass_cases += 1
            old = tuple(x for w in mass for x in (w/3,2*w/3))
            for j,q in enumerate(mass):
                pivot = [(1-q)*a if i//2==j else -q*a for i,a in enumerate(old)]
                require(sum(pivot)==0 and all(-a<=b<=a for a,b in zip(old,pivot)))
                pivot_cases += 1
                for eta in (Q(-2,3), Q(0), Q(3,4)):
                    new = [a+eta*b for a,b in zip(old,pivot)]
                    require(sum(new)==1 and min(new)>0)
                    perturb_cases += 1
orig=(Q(1,2),Q(1,2))
pivot=(Q(1,4),Q(-1,4))
require(sum(pivot)==0 and min(x+3*y for x,y in zip(orig,pivot))<0)
print(json.dumps(dict(
    exact_mass_normalizations=mass_cases,
    exact_centered_pivots=pivot_cases,
    positive_perturbation_checks=perturb_cases,
    negative_control="step bound dropped",
    scope="finite rational rate-free identities only; no moving register or AWGN convergence verified"
),sort_keys=True,indent=2))
