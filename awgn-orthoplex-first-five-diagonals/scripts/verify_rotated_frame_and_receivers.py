#!/usr/bin/env python3
"""Exact tests of metric rotation and the row, heavy, and finite receiver budgets."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from verify_multiscale_physical_projection import dot, scale, add, unit, solve, stereo, average, cancel

def rotate_frame_checks():
    count=0
    for a,b,c,d in product(range(-2,3), repeat=4):
        X=[F(1),F(a,3),F(b,5),F(0)]
        raw=[F(c,4),F(0),F(d,6),F(1)]
        Y=add(raw,X,-dot(raw,X)/dot(X,X))
        for p,q in ((1,2),(-2,3),(0,1),(1,0),(1,-1)):
            E=add(scale(p,X),Y,q)
            G=add(scale(-q*dot(Y,Y),X),Y,p*dot(X,X))
            assert dot(E,G)==0 and dot(E,E)>0 and dot(G,G)>0
            for h,k in ((-3,7),(4,-2),(0,1)):
                z=add(scale(h,X),Y,k)
                assert z==add(scale(dot(z,E)/dot(E,E),E),G,dot(z,G)/dot(G,G))
            count+=1
    print(f"PASS {count} rational metric rotations with three reconstruction vectors each")

def receivers():
    rng=Random(642601)
    rows=heavy=finite=0
    for n,ex,swap in product((3,7,13,23), ((1,2,3,4),(4,1,4,2),(2,4,1,3)), (False,True)):
      for trial in range(4):
        T=F(n**8)
        a,b,c,d=(F(n**z*(trial+1)) for z in ex)
        if swap:
            a,b,c,d=c,d,a,b
        points=[(a,F(0)),(-b,F(0)),(F(0),c),(F(0),-d),(F(1,2*max(a,b)),-F(1,2*max(c,d)))]
        P0=[[F(0)]*5+list(p) for p in points]
        pairs=[]
        for i in range(5):
            pair=[]
            for sign in (1,-1):
                jitter=[F(0) if j==i else F(rng.randrange(-4,5),256*T*T)*(1+max(0,-dot(P0[i],P0[j])))
                        for j in range(5)]+[F(0),F(0)]
                pair.append(stereo(scale(sign,unit(i)),add(jitter,P0[i],F(1,2*T))))
            pairs.append(pair)
        X=[scale(T/2,add(*p)) for p in pairs]
        V=[scale(F(1,2),add(*p,-1)) for p in pairs]
        G=[[dot(x,y) for y in V] for x in V]
        def pro(z):
            g=solve(G,[dot(z,v) for v in V])
            return add(z,average(g,V),-1)
        P=[pro(x) for x in X]
        h=pro(unit(5))
        z=pro(unit(6)); z=add(z,h,-dot(z,h)/dot(h,h))
        A=cancel(P[0],P[1],h); B=cancel(P[2],P[3],z)
        K=max(F(0),*(T*T*dot(u,v) for i,j in combinations(range(5),2) for u in pairs[i] for v in pairs[j]))
        s=1/T; C=K+1
        N=[1+sum(map(abs,x)) for x in X]
        assert C*s*s*sum(v*v for v in N)<=F(1,2)
        for I,J,alpha,beta in (((0,1),(2,3),A,B),((2,3),(0,1),B,A)):
            a,b=average(alpha,[X[i] for i in I]),average(beta,[X[j] for j in J])
            E=K-dot(a,b)
            LA=max(N[i]/w for i,w in zip(I,alpha,strict=True))
            LB=max(N[j]/w for j,w in zip(J,beta,strict=True))
            U=2*C*sum(w*N[i] for i,w in zip(I,alpha,strict=True))
            Vb=C*sum(w*N[j] for j,w in zip(J,beta,strict=True))
            SB=sum(N[j]**2 for j in J); SF=N[4]**2
            aa=U*s*s*LA; bb=Vb*s*s*LB; rr=C*s*s*SB; ff=U*Vb*s*s*SF
            H=2*((s+U*s**3*LA)*LB*E+C*U*s**3*SF*SB)
            M=2*((1+aa)*bb*E+rr*ff)+ff
            assert Vb*s*H+ff==M
            coeff=solve(G,[dot(a,u) for u in V])
            assert sum(N[j]*abs(coeff[j]) for j in J)<=H
            rows+=1
            for j,w in zip(J,beta,strict=True):
                actual=dot(a,X[j]); projected=dot(pro(a),P[j])
                assert w*(K-actual)<=E
                assert abs(w*(actual-projected))<=aa*E+M
                assert abs(w*projected)<=abs(K)+E+aa*E+M
                heavy+=1
            actual=dot(a,X[4]); projected=dot(pro(a),P[4])
            assert abs(actual-projected)<=aa*(K-actual)+C*N[4]*M
            finite+=1
    print(f"PASS {rows} target row, {heavy} weighted heavy receiver, and {finite} finite receiver bounds")

if __name__=='__main__':
    rotate_frame_checks()
    receivers()
