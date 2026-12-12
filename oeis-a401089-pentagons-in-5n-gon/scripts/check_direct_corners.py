#!/usr/bin/env python3
"""Independent exact corner construction (no support Fourier or mean test)."""
from functools import lru_cache
from fractions import Fraction as Q
from math import factorial, floor, ceil
from itertools import product
from polynomial_reference import cyclo, divide

def add(x, y):
    return tuple(a+b for a,b in zip(x,y))

def sub(x, y):
    return tuple(a-b for a,b in zip(x,y))

def atan_bounds(b, terms):
    v = sum((Q((-1)**k, (2*k+1)*b**(2*k+1)) for k in range(terms)), Q(0))
    alt = v + Q((-1)**terms, (2*terms+1)*b**(2*terms+1))
    return min(v,alt), max(v,alt)

def cosine_bounds(degree, order, terms=14):
    # Machin's formula; the next term controls each alternating arctangent remainder.
    a,A = atan_bounds(5,terms)
    b,B = atan_bounds(239,terms)
    lo,hi = (16*a-4*B), (16*A-4*b)
    scale = Q(2*min(degree, order-degree),order)
    centre, radius = scale*(lo+hi)/2, scale*(hi-lo)/2
    value = sum(((-1)**k*centre**(2*k)/factorial(2*k) for k in range(terms)), Q(0))
    # Taylor's Lagrange remainder since the 2*terms-th derivative is bounded by 1;
    # the 2*terms-1 coefficient is zero. Cosine is 1-Lipschitz.
    error = radius + centre**(2*terms)/factorial(2*terms)
    return value-error, value+error

class Circle:
    def __init__(self, n):
        self.n = n
        self.order = 10*n
        self.phi = cyclo(self.order)
        self.degree = len(self.phi)-1
        self.powers = tuple(self.monomial(k) for k in range(self.order))
        self.w = 2*n
        self.zero = (0,)*self.degree
        # Round outward to a shared denominator, retaining exact sign bounds
        # while performing the numerous hot-loop dot products with integers.
        denominator = 1 << 100
        self.intervals = tuple((floor(lo * denominator), ceil(hi * denominator))
                               for lo,hi in (cosine_bounds(k,self.order)
                                             for k in range(self.degree)))
    def monomial(self, k):
        rem = divide([0]*(k%self.order)+[1], self.phi)[1]
        return tuple((rem+[0]*self.degree)[:self.degree])
    @lru_cache(maxsize=65536)
    def shift(self, v, k):
        z = [0]*self.degree
        for i,c in enumerate(v):
            if c:
                for j,a in enumerate(self.powers[(i+k)%self.order]):
                    z[j] += c*a
        return tuple(z)
    @lru_cache(maxsize=65536)
    def conjugate(self, v):
        z = [0]*self.degree
        for i,c in enumerate(v):
            if c:
                for j,a in enumerate(self.powers[-i%self.order]):
                    z[j] += c*a
        return tuple(z)
    def multiply(self, u, v):
        res = self.zero
        for k,a in enumerate(u):
            if a:
                res = add(res,tuple(a*c for c in self.shift(v,k)))
        return res
    def sign(self,v):
        assert v == self.conjugate(v), "exact sign only for a real field element"
        if v == self.zero:
            return 0
        lo = sum(a*(u if a >= 0 else w) for a,(u,w) in zip(v,self.intervals) if a)
        hi = sum(a*(w if a >= 0 else u) for a,(u,w) in zip(v,self.intervals) if a)
        if lo>0: return 1
        if hi<0: return -1
        raise AssertionError("increase precision; no sign was guessed")

def direct_count(n):
    c = Circle(n)
    w = c.w
    phase = c.powers
    det = sub(phase[w],phase[-w])
    disk_limit = c.multiply(det,c.conjugate(det))
    def fits(y):
        return c.sign(sub(disk_limit,c.multiply(y,c.conjugate(y)))) >= 0
    def project(y,k):
        return sub(c.shift(y,-k*w),c.shift(c.conjugate(y),k*w))
    total = examined = matches = 0
    for parity in (0,1):
        dom = range(2-parity,5*n,2)
        offsets = {i:add(phase[i],phase[-i]) for i in dom}
        targets = {c.multiply(det,h) for h in offsets.values()}
        assert len(targets) == len(dom)
        # Every chord intersection is multiplied by det = w - conj(w).
        adjacent = {(i,j):sub(c.shift(offsets[i],w), offsets[j])
                    for i,j in product(dom, repeat=2)}
        valid_adjacent = {k for k,y in adjacent.items() if fits(y)}
        for a,b,d in product(dom,repeat=3):
            examined += 1
            if (a,b) not in valid_adjacent or (b,d) not in valid_adjacent:
                continue
            y0 = adjacent[a,b]
            y1 = c.shift(adjacent[b,d],w)
            step = sub(y1,y0)
            if c.sign(c.shift(tuple(-v for v in step),-w)) <= 0:
                continue
            y2 = add(y1,c.shift(step,w))
            # Check both remaining supporting lines by exact root-polynomial equality.
            if project(y2,3) not in targets:
                continue
            y3 = add(y2,c.shift(step,2*w))
            if project(y3,4) not in targets:
                continue
            matches += 1
            y4 = add(y3,c.shift(step,3*w))
            if all(fits(y) for y in (y2,y3,y4)):
                total += 1
    # Every allowed parity anchor occurs n times.
    return n*total,examined,matches

if __name__ == "__main__":
    expected = {1:2,2:16,3:15,4:64,5:40,6:294,7:77,8:256,9:126,10:400,11:187,12:1116}
    cases = [1,2,3,4,5,6,7,8,9,10,11,12]
    import sys
    if len(sys.argv)>1:
        cases = [int(x) for x in sys.argv[1:]]
    for n in cases:
        actual,tested,matches = direct_count(n)
        assert actual == expected[n], (n,actual,expected[n])
        print(f"n={n}: {actual} pentagons, {tested} chord triples, {matches} positive support matches",
              flush=True)
