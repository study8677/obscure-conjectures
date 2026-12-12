"""Independent checks of the aligned four-exponent certificate and even totals."""
from itertools import product
from math import gcd
from polynomial_reference import cyclo, divide
from count_exact import full
from check_generic_orbit_cardinality import direct


def four_shapes(D):
    m = 10*D
    phi = cyclo(m)
    rank = len(phi)-1
    rows = [(lambda rem: tuple((rem+[0]*rank)[:rank]))(divide([0]*i+[1],phi)[1]) for i in range(m)]
    zero = (0,)*rank
    seen = set()
    for a,b,c in product(range(m), repeat=3):
        xs = [0,a,b,c]
        if tuple(map(sum,zip(*(rows[x] for x in xs)))) != zero:
            continue
        ys = [(-x+8*D*k)%m for k,x in zip((0,1,2,4),xs)]
        if tuple(map(sum,zip(*(rows[y] for y in ys)))) == zero:
            seen.add((a,b,c))
    assert seen == {(2*D,5*D,7*D),(6*D,D,5*D)}


def classify_total(n):
    a = n//2
    D = gcd(n,3)
    if D == 1:
        exceptional = 0
    else:
        b = a//3
        exceptional = n*(25 if b%2 else 45)
    constants = n*((3*n+1)//2)
    generics = n*len(direct(a))
    assert constants+generics+exceptional == full(n)
    return constants+generics+exceptional


if __name__ == '__main__':
    four_shapes(1)
    four_shapes(3)
    tests = [*range(2,31,2),36,42,48,54,60]
    results = [(n,classify_total(n)) for n in tests]
    print(f'28000 independent four-exponent tests; {len(results)} independent full even counts; last {results[-1]}')
