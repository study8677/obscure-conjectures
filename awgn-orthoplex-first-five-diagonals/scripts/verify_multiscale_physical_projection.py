#!/usr/bin/env python3
"""Exact rational replay of finite paired-code fixtures, not a proof of limits.

Build ten genuine unit sites in seven dimensions, form their actual centroids,
axis Gram, exact moving normal projection, and the weighted groups used in
the degenerate-three and four-heavy branches. Test exact identities and
finite conservative slack/error inequalities. No floating point.
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random

def dot(x,y): return sum(t*u for t,u in zip(x,y,strict=True))
def scale(c,x): return [c*y for y in x]
def add(x,y,c=1): return [a+c*b for a,b in zip(x,y,strict=True)]
def zeros(n): return [F(0)]*n
def unit(i,d=7): return [F(k==i) for k in range(d)]

def solve(A,b):
    M=[list(row)+[v] for row,v in zip(A,b,strict=True)]
    k=len(M)
    for i in range(k):
        j=next(j for j in range(i,k) if M[j][i])
        M[i],M[j]=M[j],M[i]
        M[i]=scale(1/M[i][i],M[i])
        for j in range(k):
            if i!=j: M[j]=add(M[j],M[i],-M[j][i])
    return [row[-1] for row in M]

def stereo(e,u):
    assert dot(e,u)==0
    p=dot(u,u)
    v=scale(1/(1+p),add(scale(1-p,e),u,2))
    assert dot(v,v)==1
    return v

def average(weights, array):
    ans=zeros(len(array[0]))
    for w,v in zip(weights,array,strict=True): ans=add(ans,v,w)
    return ans

def cancel(u,v,h):
    a,b=dot(u,h),dot(v,h)
    assert a>0>b
    W=[-b/(a-b),a/(a-b)]
    assert sum(W)==1 and all(w>0 for w in W)
    assert dot(average(W,[u,v]),h)==0
    return W

def run():
    rnd=Random(217121)
    count=identity=budgets=physical_bounds=0
    for branch in (3,4):
      for n in (3,5,9,17,31,63):
       for ex in ((1,2,3,4),(4,1,4,2),(5,3,2,1),(3,5,1,4)):
        for trial in range(5):
            T=F(n**9)
            a,c,b,d=[F(n**i*(trial+1)) for i in ex]
            w=F(trial+1,n)
            if branch==4:
                planar=[(a,F(0)),(-c,F(0)),(F(0),b),(F(0),-d),(w/max(a,c), -w/max(b,d))]
            else:
                W=F(n*(trial+1),2)
                planar=[(a,-W),(-c,-W),(F(0),b),(w/max(a,c),-1/(W+1)),(-w/max(a,c),-1/(W+1))]
            S=[[dot(u,v) for v in planar] for u in planar]
            pairs=[]
            for i in range(5):
                uv=[]
                for sign in (1,-1):
                    axial=[F(0) if j==i else F(rnd.randrange(-5,6),512)*(1+max(0,-S[i][j]))/T**2
                            for j in range(5)]
                    uv.append(stereo(scale(sign,unit(i)),axial+scale(1/(2*T),planar[i])))
                pairs.append(uv)
            c0=[scale(F(1,2),add(*v)) for v in pairs]
            axes=[scale(F(1,2),add(*p,-1)) for p in pairs]
            X=[scale(T,v) for v in c0]
            N=[max(F(1),sum(map(abs,v))) for v in X]
            Q=sum((a/T)**2 for a in N)
            G=[[dot(u,v) for v in axes] for u in axes]
            VS=[[dot(x,u) for u in axes] for x in X]
            C=[[dot(x,u) for u in X] for x in X]
            K=max(F(1),*(T*T*dot(u,v) for i,j in combinations(range(5),2)
                        for u in pairs[i] for v in pairs[j]))
            assert K<=128,(branch,n,trial,K)
            D=[[K-C[i][j] for j in range(5)] for i in range(5)]
            for i,j in combinations(range(5),2):
                assert max(abs(VS[i][j]*T), abs(VS[j][i]*T), abs(G[i][j]*T*T)) <= D[i][j]
                assert VS[i][i]==VS[j][j]==0
            def proj(z):
                g=solve(G,[dot(z,u) for u in axes])
                return add(z,average(g,axes),-1)
            P=[proj(x) for x in X]
            for i,j in combinations(range(5),2):
                assert C[i][j]-dot(P[i],P[j])==dot(VS[i],solve(G,VS[j]))
                identity+=1
            h=proj(unit(5))
            q=proj(unit(6))
            if branch==3:
                q=P[2]
                h=add(h,q,-dot(h,q)/dot(q,q))
                A=cancel(P[0],P[1],h)
                B=[F(1)]; I=[0,1]; J=[2]; R=[3,4]
            else:
                q=add(q,h,-dot(q,h)/dot(h,h))
                A=cancel(P[0],P[1],h); B=cancel(P[2],P[3],q)
                I=[0,1]; J=[2,3]; R=[4]
            v=average(A,[P[i] for i in I]); z=average(B,[P[j] for j in J])
            U=sum(a1*b1*C[i][j] for a1,i in zip(A,I,strict=True) for b1,j in zip(B,J,strict=True))
            PP=dot(v,z); E=K-U
            assert E>=0 and abs(U-PP)<=128*Q*(1+E)
            assert E==sum(a1*b1*D[i][j] for a1,i in zip(A,I,strict=True)
                         for b1,j in zip(B,J,strict=True))
            C0=K+1
            q0=1/T
            small=C0*Q
            assert small<=F(1,2)
            LA=max(N[i]/a1 for a1,i in zip(A,I,strict=True))
            LB=max(N[j]/b1 for b1,j in zip(B,J,strict=True))
            Pm=2*C0*sum(a1*N[i] for a1,i in zip(A,I,strict=True))
            Qm=C0*sum(b1*N[j] for b1,j in zip(B,J,strict=True))
            SB=sum(N[j]**2 for j in J)
            SF=sum(N[r]**2 for r in R)
            av=Pm*q0*q0*LA; bv=Qm*q0*q0*LB
            rv=C0*q0*q0*SB; fv=Pm*Qm*q0*q0*SF
            budget=av*E+2*Qm*q0*((q0+Pm*q0**3*LA)*LB*E+C0*Pm*q0**3*SF*SB)+fv
            assert budget==(av+2*bv*(1+av))*E+fv*(1+2*rv)
            assert abs(U-PP)<=budget
            physical_bounds+=1
            budgets+=1
            if branch==4:
                assert PP==0
                for weights, ids, lifted in ((A,I,v),(B,J,z)):
                    U2=sum(a1*C[i][4] for a1,i in zip(weights,ids,strict=True))
                    assert abs(U2-dot(lifted,P[4]))<=256*Q*(1+K-U2)
                    budgets+=1
            elif PP<0:
                t=PP/dot(P[2],P[2])
                assert v==scale(t,P[2])
                Wt=[a1/(1-t) for a1 in A]+[-t/(1-t)]
                assert average(Wt,[P[0],P[1],P[2]])==zeros(7)
                for r in R:
                    U2=sum(a1*C[i][r] for i,a1 in enumerate(Wt))
                    assert abs(U2)<=256*Q*(1+K-U2)
                    budgets+=1
            count+=1
    print(f"PASS {count} rational paired-code fixtures, {identity} exact inverse-projection identities, "
          f"and {budgets} finite multiscale transfer budgets")
    print(f"PASS {physical_bounds} exact physical grouped-budget instances and dimensionless reductions")

def check_matrix_budgets():
    rng=Random(518713)
    inverses=boxes=0
    for dim in range(1,8):
        for _ in range(26):
            N=[F(2**rng.randrange(11),rng.randrange(1,8)) for j in range(dim)]
            S=sum(w*w for w in N)
            c=1/(4*S)
            H=[[c*N[i]*N[j]*F(rng.randrange(-9,10),9) for j in range(dim)]
               for i in range(dim)]
            G=[[F(i==j)-H[i][j] for j in range(dim)] for i in range(dim)]
            for j in range(dim):
                v=solve(G,unit(j,dim))
                for i in range(dim):
                    assert abs(v[i]-F(i==j))<=2*c*N[i]*N[j]
                    inverses+=1
            beta=[F(i+1,dim*(dim+1)//2) for i in range(dim)]
            E=[F(rng.randrange(12),rng.randrange(1,10)) for i in range(dim)]
            a,b,h=F(1,6),F(2,9),F(3,88)
            L=max(v/w for v,w in zip(N,beta,strict=True))
            U=dot(beta,E)
            rhs=[(a*E[i]+b*N[i])*F(rng.randrange(-9,10),9) for i in range(dim)]
            x=solve(G,rhs)
            R=2*(a*L*U+b*S)
            assert dot(N,list(map(abs,x)))<=R
            for i in range(dim):
                assert abs(x[i])<=a*E[i]+b*N[i]+c*N[i]*R
            y=[h*N[i]*F(rng.randrange(-9,10),9) for i in range(dim)]
            assert abs(dot(x,y))<=h*R
            boxes+=1
    print(f"PASS {inverses} exact weighted inverse-entry checks and {boxes} target row/dot budgets")


if __name__=='__main__':
    run()
    check_matrix_budgets()

