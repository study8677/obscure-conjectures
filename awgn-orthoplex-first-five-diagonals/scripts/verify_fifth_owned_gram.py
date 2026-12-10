#!/usr/bin/env python3
"""Exact nonzero Gram corrections on rational codes, with duplicate row owners.
Tests the static estimate, not its asymptotic applications.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from verify_fifth_triangle_finite_sides import bases
from verify_fifth_weighted_frame import dot, mix, sub

def size(x):
    return 1+sum(map(abs,x))

def basis(d,i):
    return tuple(Q(j==i) for j in range(d))

def rotate(v,i,j,q):
    c,s=(1-q*q)/(1+q*q),2*q/(1+q*q)
    w=list(v)
    w[i],w[j]=c*v[i]-s*v[j],s*v[i]+c*v[j]
    return tuple(w)

def solve(A,b):
    U=[list(row)+[x] for row,x in zip(A,b)]
    n=len(U)
    for i in range(n):
        p=next(j for j in range(i,n) if U[j][i])
        U[i],U[p]=U[p],U[i]
        d=U[i][i]
        U[i]=[v/d for v in U[i]]
        for j in range(n):
            if j!=i:
                d=U[j][i]
                U[j]=[v-d*w for v,w in zip(U[j],U[i])]
    return [row[-1] for row in U]

def run(r,flip,rng):
    d=r+3
    T=Q(100000)
    sites=[]
    frames=[]
    z=[]
    owner=[]
    M=Q(0)
    tau=Q(5,16)**2
    for i,v in enumerate(bases(r)):
        x,y=(Q(rng.randrange(-14,15),2*T) for _ in range(2))
        s=(1-x*x-y*y)/(1+x*x+y*y)
        tail=(2*x/(1+x*x+y*y),2*y/(1+x*x+y*y))
        keys=(0,1) if i==0 else (i+1,)
        rr=((keys[0],(i+2)%(r+1),Q(rng.choice((-3,-2,1,2,3)),T*T)), (keys[0],d-2,Q(rng.choice((-2,-1,1,2)),T*T)))
        def move(v):
            for k,j,q in rr:
                v=rotate(v,k,j,q)
            return v
        assert all(k!=j for k,j,_ in rr)
        v=[move(tuple(s*t for t in w)+tail) for w in v]
        sites.append(v)
        weights=(Q(3,8),Q(5,16),Q(5,16)) if i==0 else (Q(1,2),Q(1,2))
        center=mix(v,weights)
        z.append(tuple(T*t for t in center))
        uv=[move(basis(d,k)) for k in keys]
        dif=[sub(w,v[0]) for w in v[1:]]
        coeff=[(Q(-5)/(16*s),Q(-5)/(16*s)),(Q(5)/(8*s),Q(-5)/(8*s))] if i==0 else [(Q(-1)/(2*s),)]
        for a,c in zip(uv,coeff):
            assert a==mix(dif,c) and dot(a,center)==0 and dot(a,a)==1
            M=max(M,sum(map(abs,c)))
        owner.extend([i]*len(uv))
        frames.extend(uv)
    assert len(owner)==r+1 and all(dot(x,x)==1 for block in sites for x in block)
    K=max([Q(0)]+[T*T*dot(x,y) for i,j in combinations(range(r),2) for x in sites[i] for y in sites[j]])
    D=lambda i,j:K-dot(z[i],z[j])
    N=[size(z[i]) for i in owner]
    a,g=M/(tau*T),2*M*M/(tau*T*T)
    h,b=g*(K+1),a*(K+1)
    W=[[dot(u,v) for v in frames] for u in frames]
    assert h*sum(x*x for x in N)<=Q(1,2)
    nz=0
    for i,j in product(range(len(owner)),repeat=2):
        v=abs(Q(i==j)-W[i][j])
        if owner[i]==owner[j]:
            assert v==0
        else:
            assert v<=g*D(owner[i],owner[j])
            nz+=bool(v)
        assert v<=h*N[i]*N[j]
    for j,k in product(range(r),range(len(owner))):
        u=abs(dot(z[j],frames[k]))
        if j==owner[k]:
            assert u==0
        else:
            assert u<=a*D(j,owner[k])
        assert u<=b*size(z[j])*N[k]
    A,B=([2,3],[0,1]) if flip else ([0,1],[2,3])
    aa=[Q(rng.randrange(1,7)) for _ in A]
    bb=[Q(rng.randrange(1,7)) for _ in B]
    aa=[v/sum(aa) for v in aa]
    bb=[v/sum(bb) for v in bb]
    X,Y=mix([z[i] for i in A],aa),mix([z[i] for i in B],bb)
    la=max(size(z[i])/u for i,u in zip(A,aa))
    lb=max(size(z[j])/v for j,v in zip(B,bb))
    p=2*b*sum(u*size(z[i]) for i,u in zip(A,aa))
    q=b*sum(v*size(z[j]) for j,v in zip(B,bb))
    E=sum(u*v*D(i,j) for (i,u),(j,v) in product(zip(A,aa),zip(B,bb)))
    G=solve(W,[dot(X,w) for w in frames])
    rhs=[dot(Y,w) for w in frames]
    assert all(abs(c)<=p*n for c,n in zip(G,N))
    assert all(abs(c)<=q*n for c,n in zip(rhs,N))
    u=sum(i in A for i in owner)
    v=sum(i in B for i in owner)
    SB=sum(n*n for i,n in zip(owner,N) if i in B)
    SF=sum(n*n for i,n in zip(owner,N) if i not in A+B)
    bud=a*p*u*la*E+2*q*((a+g*p*u*la)*v*lb*E+h*p*SF*SB)+p*q*SF
    corr=dot(G,rhs)
    assert abs(corr)<=bud
    CY=solve(W,rhs)
    remainder=sub(X,mix(frames,G))
    assert corr==dot(X,Y)-dot(remainder,sub(Y,mix(frames,CY)))
    ns=0
    for j,w in zip(B,bb):
        rhs_j=[dot(z[j],v) for v in frames]
        gj=solve(W,rhs_j)
        correction_j=w*dot(G,rhs_j)
        assert abs(correction_j)<=bud
        assert correction_j==w*(dot(X,z[j])-dot(remainder,sub(z[j],mix(frames,gj))))
        ns+=bool(correction_j)
    # Finite receiver relative error with unrelated target-owned rows
    # still present. These rows are controlled by the target gap E.
    bound_f=2*q*((a+g*p*u*la)*v*lb*E+h*p*SF*SB)+p*q*SF
    nf=0
    for j in sorted(set(range(r))-set(A)-set(B)):
        rhs_j=[dot(z[j],v) for v in frames]
        gj=solve(W,rhs_j)
        correction_j=dot(G,rhs_j)
        e_j=K-dot(X,z[j])
        assert e_j>=0
        assert abs(correction_j)<=a*p*u*la*e_j+size(z[j])*bound_f
        assert correction_j==dot(X,z[j])-dot(remainder,sub(z[j],mix(frames,gj)))
        nf+=bool(correction_j)
    return nz,bool(corr),ns,nf

def main():
    rng=Random(473899651)
    n,g,c,t,f=0,0,0,0,0
    for r,flip in product(range(5,9),(False,True)):
        for _ in range(6):
            x,y,z,q=run(r,flip,rng)
            n+=1
            g+=x
            c+=y
            t+=z
            f+=q
    assert c and g and t and f
    print(f"PASS {n} exact rational owned-row Gram fixtures, {g} nonzero off-diagonal entries, {c} nonzero projected dot corrections, {t} restricted-receiver corrections, {f} finite-receiver corrections")

if __name__=="__main__":
    main()
