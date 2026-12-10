#!/usr/bin/env python3
"""Exact rational finite recurrence/upper-bound fixtures for the exp construction."""
from fractions import Fraction as Q


def verify():
    cases=0
    for n in range(81):
        a=Q(n,8)
        terms=[Q(1)]
        sums=[Q(1)]
        for k in range(1,65):
            terms.append(terms[-1]*a/k)
            sums.append(sums[-1]+terms[-1])
        assert sums[1]==1+a
        assert all(x<=y for x,y in zip(sums,sums[1:]))
        threshold=2*n//8+1
        assert all(2*terms[k+1]<=terms[k] for k in range(threshold,64))
        assert all(sums[k]+terms[k]<=sums[threshold]+terms[threshold] for k in range(threshold,65))
        assert all((1-a)*P+a*T<=1 for P,T in zip(sums,terms,strict=True))
        if a<1:
            assert all(1/P>=1-a for P in sums)
        assert all(1/P<=1/(1+a) for P in sums[1:])
        cases+=1
    print(f"PASS {cases} exact exponential recurrence, tail-halving, and reciprocal-bound fixtures")


if __name__ == "__main__":
    verify()
