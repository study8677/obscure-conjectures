#!/usr/bin/env python3
"""Exact rational tests of sign-independent clipped mixing and row bounds."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from verify_multiscale_physical_projection import dot, scale, add, unit, solve, stereo, average, cancel

def scalar():
    count=0
    for rr,H,K,a,b,sign in product((F(-7),F(-1,4),F(0),F(1,11),F(3)), (F(0),F(7)),
                                      (F(0),F(4)), (F(0),F(1,5),F(1,2)), (F(0),F(2,3)), (-1,0,1)):
        W=rr*H
        U=(W+sign*(a*K+b))/(1+sign*a)
        if U>K:
            continue
        assert abs(U-W)<=a*(K-U)+b
        l=max(F(0),-rr); theta=1/(1+l); gamma=l/(1+l)
        assert theta+gamma==1 and theta>0 and gamma>=0
        assert theta*(K-U)<=2*(K+b)+2*gamma*H
        assert (theta*rr+gamma)*H==max(0,W)
        assert 0<theta<=1 and 0<=(theta*rr+gamma)*H<=K+b
        count+=1
    print(f"PASS {count} exact sign-independent clipped cross budgets")

def physical_rows():
    rng=Random(10648)
    cross_cases=finite_cases=0
    for n,k,sign in product((3,7,13), (1,2,3), (-1,0,1)):
        T=F(n**9)
        planar=[(F(n**3),F(sign*k*n,3)),(F(-n**4),F(sign*k*n,3)),(F(0),F(n**2)),
                (F(1,n**4),-F(1,n)),(-F(1,n**4),-F(2,n))]
        P=[[F(0)]*5+list(z) for z in planar]
        pairs=[]
        for i,v in enumerate(P):
            pair=[]
            for side in (1,-1):
                jitter=[F(0) if j==i else F(rng.randrange(-3,4),256*T*T)*(1+max(0,-dot(v,P[j])))
                        for j in range(5)]+[F(0),F(0)]
                pair.append(stereo(scale(side,unit(i)),add(jitter,v,F(1,2*T))))
            pairs.append(pair)
        X=[scale(T/2,add(*q)) for q in pairs]
        axes=[scale(F(1,2),add(*q,-1)) for q in pairs]
        G=[[dot(u,v) for v in axes] for u in axes]
        def project(v):
            return add(v,average(solve(G,[dot(v,u) for u in axes]),axes),-1)
        normal=list(map(project,X))
        b=normal[2]
        e=project(unit(5)); e=add(e,b,-dot(e,b)/dot(b,b))
        alpha=cancel(normal[0],normal[1],e)
        A=average(alpha,X[:2]); p=project(A)
        rho=dot(p,b)/dot(b,b)
        assert p==scale(rho,b)
        l=max(F(0),-rho); theta=1/(1+l); gamma=l/(1+l)
        K=max(F(0),*(T*T*dot(u,v) for i,j in combinations(range(5),2)
                     for u in pairs[i] for v in pairs[j]))
        C=K+1; s=1/T; N=[1+sum(map(abs,x)) for x in X]
        sf=N[3]**2+N[4]**2
        L=max(N[i]/alpha[i] for i in (0,1))
        Pm=2*C*sum(alpha[i]*N[i] for i in (0,1))
        a=Pm*s*s*L; bcoef=C*(s*N[2])**2; f=Pm*(C*N[2])*s*s*sf
        U=dot(A,X[2]); W=dot(p,b); E=K-U
        assert C*s*s*sum(x*x for x in N)<=F(1,2)
        assert abs(U-W)<=(a+2*(1+a)*bcoef)*E+(2*bcoef*f+f)
        M=max(C,theta*E-gamma*(2*N[2]**2))+1
        coeff=abs(rho)*2*C*N[2]/Pm+1
        tau=2*(s+Pm*s**3*L); H=2*N[2]**2; J=2*C*Pm*s**3*sf*N[2]
        Z=add(scale(theta,A),X[2],gamma)
        for j in (3,4):
            actual=dot(Z,X[j]); projected=dot(project(Z),normal[j])
            D=K-dot(X[2],X[j])
            multiplier=(1+coeff)*Pm*s*s*L+(tau*H+M*H*s)*s
            error=(tau*M+theta*J)*s*D+(1+coeff)*theta*Pm*C*N[j]*s*s*sf
            assert actual<=K and abs(actual-projected)<=multiplier*(K-actual)+error
            finite_cases+=1
        cross_cases+=1
    print(f"PASS {cross_cases} exact physical pair-to-singleton budgets and {finite_cases} mixed finite-receiver bounds")

if __name__=='__main__':
    scalar()
    physical_rows()
