#!/usr/bin/env python3
"""Replay the signed two-pair geometry and site/coordinate relabeling exactly."""
from fractions import Fraction as Q
from itertools import permutations, combinations
from random import Random
from verify_multiscale_physical_projection import dot, scale, add, unit, solve, stereo, average, cancel

def centered_pair(plus, minus, T):
    return scale(T/2, add(plus, minus))

def energy(sites, t):
    return sum(max(0, 1+t*t*dot(u,v)) for i,u in enumerate(sites)
               for j,v in enumerate(sites) if i!=j)

def run():
    rng=Random(195093)
    configurations=relabeled=0
    for k in (3, 5, 7):
      for sign in (-1,1):
        T=Q(k**8)
        D=(2,3)
        E=(-D[1]*sign, D[0]*sign)
        V=[scale(k**2,D),scale(-k**4,D),scale(k**3,E),scale(-k,E),[Q(1,100),Q(-1,100)]]
        planar=[[Q(0)]*5+list(v) for v in V]
        code=[]
        for i,v in enumerate(planar):
            points=[]
            for s in (1,-1):
                perturb=[Q(0) if ell==i else
                         Q(rng.randrange(-4,5),256*T*T)*(1+max(0,-dot(v,planar[ell])))
                         for ell in range(5)]+[Q(0),Q(0)]
                points.append(stereo(scale(s,unit(i)),add(perturb,v,Q(1,2*T))))
            code.append(points)
        X=[centered_pair(*p,T) for p in code]
        axes=[scale(Q(1,2),add(*p,-1)) for p in code]
        G=[[dot(x,y) for y in axes] for x in axes]
        def project(v):
            return add(v,average(solve(G,[dot(v,u) for u in axes]),axes),-1)
        u=project(unit(5)); v=project(unit(6))
        v=add(v,u,-dot(v,u)/dot(u,u))
        e=add(scale(D[0],u),v,D[1])
        f=add(scale(-sign*D[1]*dot(v,v),u),v,sign*D[0]*dot(u,u))
        assert dot(e,f)==0
        P=[project(x) for x in X]
        a=cancel(P[0],P[1],e)
        b=cancel(P[2],P[3],f)
        PA=average(a,P[:2]); PB=average(b,P[2:4])
        assert dot(PA,PB)==0
        A=average(a,X[:2]); B=average(b,X[2:4])
        cross=max(((i,j) for i in (0,1) for j in (2,3)),key=lambda ij:dot(X[ij[0]],X[ij[1]]))
        left=max((0,1),key=lambda i:dot(X[i],X[4]))
        right=max((2,3),key=lambda i:dot(X[i],X[4]))
        edges=[cross,(left,4),(right,4)]
        assert len(set(map(frozenset,edges)))==3
        weighted=dot(A,B)+dot(A,X[4])+dot(B,X[4])
        chosen=sum(dot(X[i],X[j]) for i,j in edges)
        assert chosen>=weighted
        sites=[p[0] for p in code]+[p[1] for p in code]
        ref=energy(sites,T)
        assert ref>=24+8*chosen
        for order in permutations(range(4)):
            labels=tuple(order)+(4,)
            coords=labels+(5,6)
            relabeled_code=[[tuple(u[j] for j in coords) for u in code[i]] for i in labels]
            relabeled_sites=[p[0] for p in relabeled_code]+[p[1] for p in relabeled_code]
            assert energy(relabeled_sites,T)==ref
            relabeled+=1
        configurations+=1
    print(f"PASS {configurations} signed rational cross assemblies and {relabeled} exact relabeled ordered energies")
if __name__=='__main__':
    run()
