#!/usr/bin/env python3
"""Exact finite checks of the centroid input and absorbed projection bounds."""
from fractions import Fraction as Q
from random import Random
from verify_augmented_lift import dot, linear, project, solve_columns
from verify_finite_lemmas import inv


def l1(x):
    return sum(map(abs,x))


def verify():
    rng=Random(250763)
    done=0
    for r in range(3,8):
        for h in (2**10,2**13,2**17,2**20):
            n=r+1
            base=[[Q(int(i==j)) for j in range(n)] for i in range(r)]
            groups=[]
            for b in base:
                groups.append([[sg*v+Q(rng.randint(-1,1),h) for v in b] for sg in (-1,1)])
            D=[[v-u for u,v in zip(*g,strict=True)] for g in groups]
            AA=inv([[dot(a,b) for b in D] for a in D])
            c=[solve_columns([d],g[0])[0] for d,g in zip(D,groups,strict=True)]
            w=[(1+d,-d) for d in c]
            m=[linear(g,a) for g,a in zip(groups,w,strict=True)]
            floor=min(x for a in w for x in a)
            assert floor>0 and all(sum(a)==1 for a in w)
            U=max(Q(),*(dot(x,y) for i,g in enumerate(groups)
                        for j,f in enumerate(groups) if i!=j for x in g for y in f))
            M=sum(map(l1,m))
            z=project(D,[Q(0)]*r+[Q(1)])
            zz=dot(z,z)
            assert zz>0
            B=max(abs(x) for row in AA for x in row)
            L=max(abs(x) for row in D for x in row)
            F=n*r*r*B*L
            for i,x in enumerate(m):
                p=linear(D,solve_columns(D,x))
                a=dot(z,x)/zz
                assert x==[a*v+u for v,u in zip(z,p,strict=True)] and dot(z,p)==0
                for j,d in enumerate(D):
                    assert abs(dot(x,d)) <= (U+M*l1(x))/floor
                    if i==j:
                        assert not dot(x,d)
                eta=F*M/floor
                assert l1(p)<=F*U/floor+eta*l1(x)
                if eta<=Q(1,2):
                    assert l1(p)<=2*F*U/floor+2*eta*abs(a)*l1(z)
                done+=1
    print(f"PASS {done} exact centroid projection and absorption fixtures")


if __name__=='__main__':
    verify()
