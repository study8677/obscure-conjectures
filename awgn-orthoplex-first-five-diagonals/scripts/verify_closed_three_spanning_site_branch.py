"""Exact rational finite fixtures for the closed nondegenerate three-ray branch.

The source is an actual ten-site unit code. Check cancellation and the
reciprocal-scale bound, the original-site weighted residual inequality, and
the three selected edges and their ordered tangent score. This is not a test
of infinite limits or of the separate receiver probability theorem.
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from verify_multiscale_physical_projection import solve, dot, add, scale, unit, stereo, average

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def run():
    rng=Random(8513)
    dirs=((1,0),(-1,2),(-1,-2))
    cases=budget_checks=0
    for n in (3,5,9,17,31,53):
      for powers in ((1,2,3),(3,1,5),(5,4,1),(2,5,3)):
       for trial in range(6):
        T=F(n**9); g=1/T
        ext=[scale(F(n**p*(trial+1)),a) for p,a in zip(powers,dirs,strict=True)]
        ext.extend([[F(rng.randint(-5,5),(trial+1)*n**5*24) for _ in range(2)] for k in range(2)])
        D0=[[dot(a,b) for b in ext] for a in ext]
        sites=[]
        for i in range(5):
            lr=[]
            for sign in (1,-1):
                axial=[F(0) if j==i else F(rng.randint(-4,4),512)*(1+max(0,-D0[i][j]))/T**2
                    for j in range(5)]
                lr.append(stereo(scale(sign,unit(i)),axial+scale(1/(2*T),ext[i])))
            sites.append(lr)
        axes=[scale(F(1,2),add(a,b,-1)) for a,b in sites]
        X=[scale(T/2,add(a,b)) for a,b in sites]
        N=[1+sum(map(abs,u)) for u in X]
        w=[1/z for z in N]
        G=[[dot(a,b) for b in axes] for a in axes]
        def proj(z):
            return add(z,average(solve(G,[dot(z,a) for a in axes]),axes),-1)
        p=[proj(z) for z in X]
        a,b,c=[scale(w[i],p[i][-2:]) for i in range(3)]
        d=det(a,b)
        weights=[d*det(b,c),d*det(c,a),d*d]
        assert min(weights)>0
        raw=[weights[i]*w[i] for i in range(3)]
        mass=sum(raw)
        alpha=[v/mass for v in raw]
        assert min(alpha)>0 and sum(alpha)==1
        assert average(alpha,p[:3])==[0]*7
        assert all(w[i]*N[i]==1 for i in range(5))
        K=max(F(1),*(T*T*dot(a,b) for i,j in combinations(range(5),2)
                          for a in sites[i] for b in sites[j]))
        C=K+1
        SQ=sum((g*N[i])**2 for i in range(5))
        assert C*SQ<F(1,2)
        h=min(alpha[i]*N[i] for i in range(3))
        R=max(alpha[i]*N[i] for i in range(3))/h
        L=sum(N[i]**2 for i in range(3))/h
        Pm=2*C*sum(alpha[i]*N[i] for i in range(3))
        SF=N[3]**2+N[4]**2
        assert all(N[i]<=L*alpha[i] for i in range(3))
        assert Pm*g*g*L<=2*C*3*R*sum((g*N[i])**2 for i in range(3))
        E=[]
        for r in (3,4):
            vals=[dot(X[i],X[r]) for i in range(3)]
            U=dot(alpha,vals)
            assert K-U>=0
            assert abs(U)<=Pm*g*g*L*(K-U)+Pm*C*N[r]*g*g*SF
            E.append((max(range(3),key=vals.__getitem__),r))
            budget_checks+=1
        E.append((3,4))
        assert len({frozenset(e) for e in E})==3
        cscore=sum(dot(X[i],X[j]) for i,j in E)
        S=sum(max(0,1+T*T*dot(a,b)) for i,j in E for a in sites[i] for b in sites[j])
        assert 2*S>=24+8*cscore
        cases+=1
    print(f"PASS {cases} exact three-heavy paired unit-code fixtures and {budget_checks} residual-edge budgets")

if __name__=='__main__':run()
