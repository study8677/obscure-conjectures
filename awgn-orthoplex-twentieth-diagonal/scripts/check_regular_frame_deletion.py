#!/usr/bin/env python3
"""Exact rational finite checks for the one-sided regular-frame deletion bound."""
from fractions import Fraction as Q
import json

def inverse(a):
    n=len(a)
    m=[list(row)+[Q(i==j) for j in range(n)] for i,row in enumerate(a)]
    sign=Q(1)
    for k in range(n):
        i=next((i for i in range(k,n) if m[i][k]),None)
        assert i is not None
        if i!=k:
            m[i],m[k]=m[k],m[i]
            sign=-sign
        pivot=m[k][k]
        sign*=pivot
        m[k]=[x/pivot for x in m[k]]
        for i in range(n):
            if i==k:continue
            factor=m[i][k]
            m[i]=[u-factor*v for u,v in zip(m[i],m[k],strict=True)]
    return [row[n:] for row in m],sign

def positive_definite(a):
    assert a==[list(row) for row in zip(*a)]
    return all(inverse([row[:k] for row in a[:k]])[1]>0 for k in range(1,len(a)+1))

def dot_forms(a,m,b):
    return sum(a[i]*m[i][j]*b[j] for i in range(len(a)) for j in range(len(b)))

def checked_normalization(z,q,cap):
    # Compare z/sqrt(q) <= cap without evaluating an irrational square root.
    assert q>0
    if z>=0:
        return cap>=0 and z*z<=cap*cap*q
    if cap>=0:
        return True
    return z*z>=cap*cap*q

def run_case(t,g,ci,cj,original):
    n=len(g)
    s=t*t
    K=Q(2)
    og,det=inverse(g)
    assert positive_definite(g) and det>0
    clipped=[[min(Q(0),g[i][j]) if i!=j else Q(1) for j in range(n)] for i in range(n)]
    assert positive_definite(clipped)
    oclip,_=inverse(clipped)
    assert all(z>=0 for row in oclip for z in row)
    assert s*original<=K
    assert all(s*z<=K for v in (ci,cj) for z in v)
    assert all(s*g[i][j]<=K for i in range(n) for j in range(n) if i!=j)
    ui=Q(1)-dot_forms(ci,og,ci)
    uj=Q(1)-dot_forms(cj,og,cj)
    corr=dot_forms(ci,og,cj)
    residual=original-corr
    # The Schur complement independently witnesses a realizable unit Gram.
    assert 0<ui<=1 and 0<uj<=1 and ui*uj-residual*residual>0
    full=[row+[ci[i],cj[i]] for i,row in enumerate(g)]+[ci+[Q(1),original],cj+[original,Q(1)]]
    assert positive_definite(full)
    e=max(Q(1)-ui,Q(1)-uj,-s*corr,Q(1,t**3))
    assert 0<e<=Q(1,2)
    assert ui*uj>=(1-e)**2
    X=s*original
    Z=s*residual
    assert Z<=X+e
    assert checked_normalization(Z,ui*uj,X+2*(K+1)*e)
    return e,s*corr,max(abs(s*(og[i][j]-oclip[i][j])) for i in range(n) for j in range(n))

rows=[]
total=0
scenarios=set()
for t in (8,16,31,64,127):
    s=t*t
    frames=[
        [[Q(1),Q(1,s)],[Q(1,s),Q(1)]],
        [[Q(1),Q(-1,4)],[Q(-1,4),Q(1)]],
        [[Q(1),Q(1,s),Q(-1,5)],[Q(1,s),Q(1),Q(-1,5)],[Q(-1,5),Q(-1,5),Q(1)]],
    ]
    group=[]
    for i,g in enumerate(frames):
        n=len(g)
        a=[Q(1,s),Q(-1,t),Q(-1,2*t)][:n]
        b=[Q(-1,t),Q(2,s),Q(1,s)][:n]
        for c,d in ((a,b),(a,a),(b,b)):
            for X in (-1,0,1):
                group.append(run_case(t,g,c,d,Q(X,s)))
                scenarios.add((i,n,X))
                total+=1
    rows.append(dict(t=t,max_e=str(max(e for e,_,_ in group)),
                     min_scaled_projection=str(min(c for _,c,_ in group)),
                     max_scaled_inverse_change=str(max(r for _,_,r in group))))
negative=[]
for t in (8,31,127):
    # A one-column frame with crosses ±1/t violates the scaled upper cap
    # when K=2. Its removed projection has scaled value exactly -1.
    raw_negative=t*t*Q(1,t)*Q(-1,t)
    assert raw_negative==-1 and Q(1,t)*t*t>2
    assert (1-Q(1,t*t))**2>Q(1,t**4)
    negative.append(dict(t=t,positive_scaled_cross=t,scaled_projection=str(raw_negative)))
assert total==135 and len(scenarios)==9
print(json.dumps(dict(
    scope='135 finite rational Gram/normalization fixtures, not a general limiting argument',
    checked=total,frame_count=3,by_scale=rows,missing_upper_cap_negative_controls=negative,
),indent=2,sort_keys=True))
