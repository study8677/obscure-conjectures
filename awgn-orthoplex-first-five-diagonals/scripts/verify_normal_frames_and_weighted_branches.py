"""Finite exact checks for moving normal frames and two new branch selectors."""
from fractions import Fraction as Q
from random import Random
from itertools import combinations
from verify_multiscale_physical_projection import solve, dot, add, scale, unit, stereo

def det(a,b): return a[0]*b[1]-a[1]*b[0]

def frame_replay():
    rng=Random(40637)
    count=0
    for m in (1,2,5,8):
      for n in (5,25,125):
       for _ in range(24):
        head=[[Q(i==j)+Q(rng.randint(-2,2),32*n) for j in range(m)] for i in range(m)]
        tail=[[Q(rng.randint(-8,8),n) for _ in range(2)] for _ in range(m)]
        axes=[l+r for l,r in zip(head,tail)]
        def graph(w): return solve(head,[-dot(l,w) for l in tail])+list(w)
        x=graph([Q(1),Q(0)])
        raw=graph([Q(0),Q(1)])
        slope=dot(x,raw)/dot(x,x)
        y=add(raw,x,-slope)
        assert x[-2:]==[1,0] and y[-2:]==[-slope,1]
        for v in (x,y):
            assert all(dot(v,a)==0 for a in axes) and dot(v,v)>0
        assert dot(x,y)==0
        w=[Q(rng.randint(-8,8),7),Q(rng.randint(-8,8),9)]
        assert graph(w)==add(scale(w[0]+w[1]*slope,x),scale(w[1],y))
        ac=[(Q(2),Q(0)),(Q(-1),Q(2)),(Q(-1),Q(-2))]
        u,v,wc=ac
        k=det(u,v)
        p,q,r=k*det(v,wc),k*det(wc,u),k*k
        assert min(p,q,r)>0
        inv=[Q(1,n**rng.randrange(1,7)) for _ in range(3)]
        X=[graph(scale(1/w,u)) for w,u in zip(inv,ac)]
        M=sum(w*c for w,c in zip(inv,(p,q,r)))
        weights=[w*c/M for w,c in zip(inv,(p,q,r))]
        assert min(weights)>0 and sum(weights)==1
        assert all(sum(a*z[j] for a,z in zip(weights,X))==0 for j in range(m+2))
        count+=1
    print(f"PASS {count} rational normal-graph/frame and exactly balanced-cancellation instances")

def one_ray_replay():
    rng=Random(41811)
    count=0
    for T in (8,32,128,512):
      T=Q(T)
      for _ in range(55):
        ray=[Q(rng.randint(1,9),5),Q(rng.randint(-6,6),5)]
        nr=[-ray[1],ray[0]]
        P=[add(scale(Q(-rng.randrange(9),7),ray),scale(Q(rng.randrange(-12,13),9),nr)) for _ in range(4)]
        coords=[[dot(ray,v),det(ray,v)] for v in P]
        u=[y for x,y in coords]
        a=[i for i,t in enumerate(u) if t>=0]; b=[i for i,t in enumerate(u) if t<0]
        if a and b:
            p=max(a,key=lambda i:u[i]); q=min(b,key=lambda i:u[i])
            L=[*combinations(a,2),*combinations(b,2),*((i,j) for i in a if i!=p for j in b if j!=q)]
        else:
            L=[(0,1),(0,2),(0,3)]
        assert len(L)==3 and sum(dot(P[i],P[j]) for i,j in L)>=0
        centers=[scale(T/3,ray)]+P
        sites=[[stereo(scale(s,unit(i)),[Q(0)]*5+scale(1/(2*T),z)) for s in (1,-1)]
              for i,z in enumerate(centers)]
        X=[scale(T/2,add(*item)) for item in sites]
        v=0; c=0
        for i,j in L:
            i+=1;j+=1
            vals=[T*T*dot(a,b) for a in sites[i] for b in sites[j]]
            c+=dot(X[i],X[j])
            assert sum(vals)==4*dot(X[i],X[j])
            v+=2*sum(max(0,1+a) for a in vals)
        assert v>=24+8*c
        count+=1
    print(f"PASS {count} rational oblique half-plane/one-heavy paired-site fixtures")

if __name__=='__main__':
    frame_replay()
    one_ray_replay()
