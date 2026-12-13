#!/usr/bin/env python3
"""Exact interval test for the two 106-gon crescent certificates."""
import argparse
import json
from fractions import Fraction as Q
from math import isqrt

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("orders", type=int, nargs="+", choices=[106])
p.add_argument("--inspect-pair", type=int, nargs=3, required=True, metavar=("D","B","C"))
a = p.parse_args()
digits = 43
S = 10**digits

def ceildiv(a,b):return -((-a)//b)
def intv(x,y):return x.numerator*S//x.denominator,ceildiv(y.numerator*S,y.denominator)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def sub(x,y):return add(x,neg(y))
def mul(x,y):
    z=[a*b for a in x for b in y]
    return min(z)//S,ceildiv(max(z),S)
def sq(x):
    lo=0 if x[0]<=0<=x[1] else min(x[0]**2,x[1]**2)
    return lo//S,ceildiv(max(x[0]**2,x[1]**2),S)
def sign(x):return -1 if x[1]<0 else 1 if x[0]>0 else 0
def cadd(x,y):return add(x[0],y[0]),add(x[1],y[1])
def cneg(x):return neg(x[0]),neg(x[1])
def csub(x,y):return cadd(x,cneg(y))
def norm2(x):return add(sq(x[0]),sq(x[1]))
def scale(x,t):return mul(x[0],t),mul(x[1],t)
def divide(x,y):
    assert y[0]>0
    return min(u*S//v for u in x for v in y),max(ceildiv(u*S,v) for u in x for v in y)
def times(x,n):
    assert n>=0
    return x[0]*n,x[1]*n
def jrot(x):return neg(x[1]),x[0]
def sqrt_i(x):
    assert x[0]>=0
    lo=isqrt(x[0]*S);hi=isqrt(x[1]*S)
    return lo,hi+(hi*hi<x[1]*S)

def at(x,N):
    s=sum(((-1)**j*x**(2*j+1)/Q(2*j+1) for j in range(N)),Q(0))
    q=s+(-1)**N*x**(2*N+1)/Q(2*N+1)
    return min(s,q),max(s,q)
u=at(Q(1,5),digits+7);v=at(Q(1,239),digits+7)
P=16*u[0]-4*v[1],16*u[1]-4*v[0]
assert Q(3)<P[0]<P[1]<Q(22,7)

def trig(x,error,odd):
    term=x if odd else Q(1)
    out=term;k=0
    while True:
        n=2*k+odd
        nxt=-term*x*x/((n+1)*(n+2))
        if k>=4 and abs(nxt)<=Q(1,16*S):
            return intv(min(out,out+nxt)-error,max(out,out+nxt)+error)
        out+=nxt;term=nxt;k+=1

def roots(n):
    v=[]
    for j in range(n):
        i=j if j<=n//2 else j-n
        q1,q2=(Q(2*i,n)*x for x in P)
        lo,hi=min(q1,q2),max(q1,q2)
        x=Q(lo.numerator*S//lo.denominator,S)
        err=max(abs(x-lo),abs(x-hi))
        assert abs(x)<4
        v.append((trig(x,err,0),trig(x,err,1)))
    return v

def exact(i):return i*S,i*S
def show(x,b=10**15):return [x[0]*b//S,ceildiv(x[1]*b,S)]
def abs_i(x):
    return (0 if x[0]<=0<=x[1] else min(abs(x[0]),abs(x[1])),max(abs(x[0]),abs(x[1])))

def certify(n,small,other):
    v=roots(n)
    def circle(ij):
        i,j=ij
        return cadd(v[i],v[j]),norm2(csub(v[i],v[j]))
    A,r2=circle(small);B,R2=circle(other)
    w=csub(B,A);D2=norm2(w);d=sqrt_i(D2)
    r=sqrt_i(r2);R=sqrt_i(R2)
    axis=scale(w,divide(exact(1),d)); orth=jrot(axis)
    u=divide(add(sub(r2,R2),D2),times(d,2))
    eps=add(r,u)
    internal_gap=sub(add(d,r),R)
    assert sign(sub(R,r))==1 and sign(sub(d,r))==1
    assert sign(eps)==sign(internal_gap)==1 and sign(u)==-1 and sign(sub(add(r,R),d))==1
    K=csub(A,scale(axis,r));h=sqrt_i(times(mul(r,eps),2))
    un=sign(sub(sub(sqrt_i(norm2(K)),h),exact(2)))
    def bounds_ball(C,R0):
        q=sqrt_i(norm2(csub(K,C)))
        lo=sub(sub(q,h),R0);hi=sub(add(q,h),R0)
        return (1,lo) if sign(lo)==1 else (-1,neg(hi)) if sign(hi)==-1 else (0,(0,0))
    def bounds_box(C,rr2):
        W=csub(K,C)
        # z = K + axis*x + orth*y, rectangle 0 <= x <= eps, |y| <= h
        wd=add(mul(W[0],axis[0]),mul(W[1],axis[1]))
        wt=add(mul(W[0],orth[0]),mul(W[1],orth[1]))
        xm=(0,eps[1]);ym=(-h[1],h[1])
        f=sub(add(sq(add(wd,xm)),sq(add(wt,ym))),rr2)
        t=sign(f)
        return t,f if t==1 else neg(f) if t==-1 else (0,0)
    status={"ball_clear":0,"box_clear":0}
    unresolved=[]; mb=mt=None
    for i in range(n):
        for j in range(i+1,n):
            if (i,j) in (small,other):continue
            C,rr2=circle((i,j))
            t,q=bounds_ball(C,sqrt_i(rr2))
            if t:
                status["ball_clear"]+=1;mb=q[0] if mb is None else min(mb,q[0]);continue
            t,q=bounds_box(C,rr2)
            if t:
                status["box_clear"]+=1;mt=q[0] if mt is None else min(mt,q[0]);continue
            unresolved.append((i,j))
    return dict(n=n,defining=(small,other),cap_width_scaled_1e15=show(eps),
                enclosing_radius_scaled_1e15=show(h),external_to_unit_via_ball=un,
                gap_scaled_1e15=show(internal_gap),checked=status,
                ball_distance_margin_lower_scaled_1e15=None if mb is None else mb*10**15//S,
                box_power_margin_lower_scaled_1e15=None if mt is None else mt*10**15//S,
                unresolved=unresolved)
for n in a.orders:
    assert a.inspect_pair
    d,b,c=a.inspect_pair
    print(json.dumps(certify(n,(0,d),(b,c)),sort_keys=True))
