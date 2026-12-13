#!/usr/bin/env python3
"""Rational finite checks for square brackets, exact charts and scale transfer."""
from fractions import Fraction as Q
from math import isqrt
import json


def require(ok, label):
    if not ok:
        raise ValueError(label)


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def scale(c,x):
    return tuple(c*y for y in x)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def basis(d,i):
    return tuple(Q(int(j==i)) for j in range(d))


def rotate(x,i,j,a):
    c=(1-a*a)/(1+a*a)
    s=2*a/(1+a*a)
    y=list(x)
    y[i],y[j]=c*x[i]-s*x[j],s*x[i]+c*x[j]
    return tuple(y)


def combo(c,cols):
    return tuple(dot(c,row) for row in zip(*cols))


brackets=halving=charts=norms=scale_checks=heavy=0
for i in range(93):
    s=Q((i*i+11*i)%103,1+i%17)
    if i%13==0:
        s=Q(i*i,17*17)
    lo,hi=Q(0),s+1
    width=s+1
    samples=[width]
    for n in range(65):
        m=(lo+hi)/2
        if m*m<=s:
            lo=m
        else:
            hi=m
        require(0<=lo<=hi and lo*lo<=s<=hi*hi,"square bracket")
        require(hi-lo==width/2,"exact halving")
        width=hi-lo
        samples.append(width)
        brackets+=1
    # An independent integer-floor check of the same real root.
    k=10**24
    r=isqrt((s.numerator*k*k)//s.denominator)
    require(Q(r,k)<=hi and lo<=Q(r+1,k),"independent square-root bracket")
    for a,b in zip([0,2,6,19,38],[2,6,19,38,65]):
        require(samples[b]<=samples[a]/2,"strictly reindexed halving")
        halving+=1
for d in range(2,9):
    for r in range(d):
        k=d-r
        for seed in range(7):
            for t in [5,17,53,101]:
                axes=[basis(d,j) for j in range(d)]
                for a in range(d-1):
                    axes=[rotate(v,a,a+1,Q((seed+a)%7-3,t)) for v in axes]
                W,N=axes[:r],axes[r:]
                x=[Q((seed+3*j)%11-5,1+j) for j in range(d)]
                y0=[Q((seed+5*j)%13-6,1+j) for j in range(k)]
                y=combo(y0,N)
                xx=tuple(dot(a,x) for a in N)
                yy=tuple(dot(a,y) for a in N)
                require(yy==tuple(y0) and combo(yy,N)==y,"exact normal reconstruction")
                require(not any(dot(a,y) for a in W) and dot(xx,yy)==dot(x,y),"normal isometry")
                charts+=1
                L=Q(t*t)
                P=scale(L,N[0])
                w=scale(Q(1,t),W[0]) if W else scale(Q(0),P)
                Z=add(P,w)
                err=sub(Z,P)
                A=1+L
                require(scale(A,scale(1/A,err))==err,"finite residual ratio")
                require(scale(A/L,scale(1/A,err))==scale(1/L,err) and 1<=A/L<=2,
                        "heavy residual conversion")
                scale_checks+=1
                require(dot(P,P)==L*L and dot(scale(1/L,P),scale(1/L,P))==1,
                        "physical norm normalization")
                norms+=1
                q1=N[0]
                q2=N[1] if k>1 else scale(-1,N[0])
                x1=scale(L,q1)
                l2=Q(t**3)
                x2=scale(l2,q2)
                K=Q(2)
                require(dot(q1,q2)<=0 and dot(x1,x2)<=K and
                        K-dot(x1,x2)<=(K+1)*(1+L)*(1+l2),
                        "nonacute heavy normalized geometry")
                heavy+=1
packing=0
for g in range(11):
    for seed in range(17):
        sizes=[(3*j+seed)%6 for j in range(g)]
        direct=[(j,k) for j,n in enumerate(sizes) for k in range(n)]
        def unpack(ns,i,base=0):
            if i<ns[0]:
                return (base,i)
            return unpack(ns[1:],i-ns[0],base+1)
        packed=[unpack(sizes,i) for i in range(sum(sizes))]
        require(packed==direct and len(set(packed))==sum(sizes),"owner-axis packing bijection")
        packing+=1
print(json.dumps({"midpoint_bracket_checks":brackets,"strict_subsequence_width_checks":halving,
                  "normal_chart_checks":charts,"exact_norm_checks":norms,
                  "residual_scale_conversions":scale_checks,"heterogeneous_axis_packings":packing,"heavy_cross_cap_checks":heavy,
                  "range":"finite exact rational examples; no assertion of limit or full stage progress"},
                 sort_keys=True,indent=2))
