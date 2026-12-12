#!/usr/bin/env python3
"""Exact terminal histogram comparison using interval differences."""
from collections import Counter
from sys import argv
from compositions import grow

d = int(argv[1]) if len(argv) > 1 else 10
s = int(argv[2]) if len(argv) > 2 else 8

def check(pool, N):
    lhs = [0]*(N+4)
    rhs_delta = [0]*(N+4)
    nonterminal_excess_count = 0
    for b, w in pool.items():
        i = len(b)-1
        for h in range(i):
            a = b[h]
            if a > 1:
                lhs[i-h+b[i]] += (a-1)*w
                rhs_delta[h+2] += w
                rhs_delta[h+a+1] -= w
                nonterminal_excess_count += (a-1)*w
    r = 0
    for j in range(N+4):
        r += rhs_delta[j]
        assert r == lhs[j], (j,r,lhs[j])
    return nonterminal_excess_count

if __name__ == '__main__':
    seeds = [()] + [tuple([1]*k) for k in range(1,s+1)] + [(k,) for k in range(2,s+1)]
    for seed in seeds:
        pool = Counter({seed:1})
        for n in range(d+1):
            marks = check(pool, sum(seed)+n)
            if n < d:
                pool = grow(pool)
        print(f'{seed} depth {d}: {sum(pool.values())} histories; {marks} marked excess positions',flush=True)
