"""Exact arithmetic verification of dot products in the auxiliary energy upper construction."""
from fractions import Fraction
from itertools import combinations

checked = 0
for h in range(1, 13):
    for k in range(3, 16):
        for T in (2, 3, 7, 32, 127):
            a, b = Fraction(T**2), Fraction(-1, T)
            x = [tuple(a if i == j else b for j in range(h)) for i in range(h)]
            x += [(b,) * h] * k
            for i, j in combinations(range(h+k), 2):
                dot = sum(a1*b1 for a1, b1 in zip(x[i], x[j]))
                expected = (-2*T + Fraction(h-2,T*T) if j<h else
                            -T + Fraction(h-1,T*T) if i<h else Fraction(h,T*T))
                if dot != expected:
                    raise AssertionError((h,k,T,i,j,dot,expected))
                checked += 1
print(f"PASS {checked} exact auxiliary rank-h pair identities")
