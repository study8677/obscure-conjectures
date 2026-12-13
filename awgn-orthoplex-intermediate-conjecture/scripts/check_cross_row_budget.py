#!/usr/bin/env python3
"""Finite exact stress cases for the scalar cross-child row budget."""
import itertools
import json
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ValueError("cross-row scalar budget failed")

lengths=(Q(1,2**42),Q(1),Q(3,5),Q(2**43+1))
weights=(Q(1,2**11),Q(1,3),Q(1))
scales=(Q(1,7),Q(1),Q(5))
cases=equality=0
for la,lb,a,b,c,mu,nu,sigma in itertools.product(
        lengths,lengths,weights,weights,scales,(Q(1,2),Q(1)),(Q(0),Q(1)),(Q(1),Q(5,4))):
    cd,ch,ca = c, c+1, 2*c+1
    mass_a=Q(1,1)/(1+ch*la/lb)
    mass_b=mu*ch*mass_a*la/lb
    total=cd*la*lb
    score=nu*total/(a*b)
    profile=sigma*la/(ca*a)
    check(a*b*score<=total and mass_b*lb<=ch*mass_a*la and la<=ca*a*profile)
    left=mass_b*b*score
    right=cd*ch*ca*ca*mass_a*a*profile*profile
    check(left<=right)
    cases+=1
    equality+=left==right
# Use the all-unit saturated case, and violate exactly one of its
# premises in each mutant.
negative_controls={}
mutants = {
    "individual deficit bound removed": (Q(2), Q(1), Q(1), Q(1), Q(1)),
    "cross macro deficit bound removed": (Q(2), Q(2), Q(1), Q(1), Q(1)),
    "harmonic mass bound removed": (Q(1), Q(1), Q(2), Q(1), Q(1)),
    "owner comparison removed": (Q(2), Q(2), Q(2), Q(2), Q(1)),
}
for j,(name,(score,total,mb,la,profile)) in enumerate(mutants.items()):
    premises=(score<=total,total<=la,mb<=la,la<=profile)
    check(not premises[j] and sum(premises)==3)
    check(mb*score>profile*profile)
    negative_controls[name]=int(mb*score/(profile*profile))
print(json.dumps(dict(exact_cases=cases,saturated_cases=equality,
    largest_to_smallest_length_ratio=str(max(lengths)/min(lengths)),
    unit_saturation_violation_factors=negative_controls,
    scope="finite rational scalar inequalities only; no geometric deficits established"),sort_keys=True,indent=2))
