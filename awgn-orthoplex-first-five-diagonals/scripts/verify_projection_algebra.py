#!/usr/bin/env python3
"""Independent exact Laplacian/Gram and nonnegative inverse fixtures."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from verify_finite_lemmas import inv

def laplace(n,rng):
    C=[[Q(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            if j!=i+1 and rng.randrange(2):continue
            w=Q(rng.randrange(1,20),rng.randrange(1,21))
            C[i][i]+=w;C[j][j]+=w;C[i][j]-=w;C[j][i]-=w
    return C

def dot(p,q):return sum(a*b for a,b in zip(p,q,strict=True))
def mv(M,x):return [dot(row,x) for row in M]

def main():
    rng=Random(92517)
    for n in range(1,13):
        for case in range(24):
            L=laplace(n,rng);D=[Q(rng.randrange(1,11),rng.randrange(1,12)) for _ in range(n)]
            # D L D is singular and its strictly positive null vector is 1/D.
            B=[[D[i]*D[j]*L[i][j] for j in range(n)] for i in range(n)]
            assert mv(B,[1/d for d in D])==[0]*n
            if n>1:inv([row[:-1] for row in B[:-1]]) # rank n-1 independently
            for i in range(n):B[i][i]+=Q(rng.randrange(1,8),rng.randrange(1,13))
            P=inv(B)
            assert min(min(r) for r in P)>=0
            assert all(dot(B[i],[P[j][k] for j in range(n)])==int(i==k)
                       for i,k in product(range(n),repeat=2))
            y=[Q(rng.randrange(0,15),rng.randrange(1,13)) for _ in range(n)]
            x=mv(P,y);assert min(x)>=0 and mv(B,x)==y
    print('PASS 288 exact rational connected-block and SPD Z-matrix fixtures')
if __name__=='__main__':main()
