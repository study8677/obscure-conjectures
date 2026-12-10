#!/usr/bin/env python3
"""Exact finite fixtures for the near-identity solve estimate."""
from fractions import Fraction as Q
from random import Random
from verify_finite_lemmas import inv

def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def mv(A,x):return [dot(row,x) for row in A]
def sup(x):return max(map(abs,x))
def main():
    rng=Random(286209)
    trials=0
    for m in range(1,15):
        for i in range(36):
            delta=Q(1, 4*m+i)
            A=[[Q(int(j==k))+delta*Q(rng.randint(-5,5),5)
                for k in range(m)] for j in range(m)]
            assert max(abs(A[j][k]-int(j==k)) for j in range(m) for k in range(m))<=delta
            Ai=inv(A)
            b=[Q(rng.randint(-20,20),rng.randint(1,19)) for j in range(m)]
            x=mv(Ai,b)
            assert mv(A,x)==b and sup(x)<=2*sup(b)
            x0=[Q(rng.randint(-20,20),rng.randint(1,23)) for j in range(m)]
            res=[a-bb for a,bb in zip(b,mv(A,x0),strict=True)]
            assert sup([a-bb for a,bb in zip(x,x0,strict=True)])<=2*sup(res)
            trials+=1
    print(f"PASS {trials} exact rational near-identity inverse/solve fixtures")
if __name__=='__main__':main()
