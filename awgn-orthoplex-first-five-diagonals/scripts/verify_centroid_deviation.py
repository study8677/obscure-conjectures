#!/usr/bin/env python3
"""Deterministic rational checks of weighted deficits and scaled transverse errors."""
from fractions import Fraction as Q
from random import Random


def main():
    rng = Random(510312)
    trials = 0
    for d in range(1, 11):
        for _ in range(40):
            raw = [Q(rng.randint(1, 12)) for _ in range(d)]
            w = [v/sum(raw) for v in raw]
            c = min(w)
            u = Q(rng.randint(-4, 10), 3)
            a = [u-Q(rng.randint(0, 36), 7) for _ in range(d)]
            deficit = u-sum(wi*ai for wi,ai in zip(w,a,strict=True))
            assert all(c*abs(x-y) <= deficit for x in a for y in a)
            s,e,A,B,H = (Q(rng.randint(1, 16), rng.randint(1, 19)) for _ in range(5))
            p = [(e*A+H/s)*Q(rng.randint(-7, 7),7) for _ in a]
            q = [(e*B+H/s)*Q(rng.randint(-7, 7),7) for _ in a]
            rhs = d*(e*e*s*A*B+e*H*(A+B)+H*H/s)
            assert abs(s*sum(x*y for x,y in zip(p,q,strict=True))) <= rhs
            M,N = Q(rng.randint(1, 30)),Q(rng.randint(1, 30))
            x,y = M*Q(rng.randint(0,10),10),N*Q(rng.randint(0,10),10)
            assert 0 <= s*x*y <= max(s*x*M,s*y*N)
            trials += 1
    print(f"PASS {trials} exact weighted-deficit, transverse-error, and retained pair fixtures")


if __name__ == "__main__":
    main()
