#!/usr/bin/env python3
"""Exact rational checks of the square-root-free upper construction."""
from fractions import Fraction as Q
from itertools import combinations
from verify_augmented_lift import dot


def stereo(e,u):
    p=dot(u,u)
    return [((1-p)*x+2*y)/(1+p) for x,y in zip(e,u,strict=True)]


def verify():
    count=0
    for k in range(3,11):
        for gap in range(1,7):
            d=k+gap
            eye=[[Q(int(i==j)) for j in range(d)] for i in range(d)]
            for n in (8,16,64):
                a=Q(1,n*n)
                t=n**3
                u=[Q(0)]*k+[-a]*gap
                code=[stereo([sign*x for x in eye[i]],u)
                      for i in range(k) for sign in (1,-1)]
                code+= [stereo(eye[i],[Q(0)]*k+[0 if j==i else -a for j in range(k,d)])
                        for i in range(k,d)]
                assert all(dot(x,x)==1 for x in code)
                for scale in (Q(t), Q(2*n+1,2)**3, (n+1)**3-1):
                    assert t<=scale<(n+1)**3
                    cross=0
                    for i,j in combinations(range(len(code)),2):
                        p=scale*dot(code[i],code[j])
                        if j<2*k and i//2!=j//2:
                            assert 0<=p<=Q(32*gap,n)
                            cross+=1
                        else:
                            assert p<=-Q(n,2)
                    assert 2*cross==4*k*(k-1)
                    count+=1
    print(f"PASS {count} exact rational unit upper-configuration fixtures")


if __name__ == '__main__':
    verify()
