#!/usr/bin/env python3
"""Replay a supplied odd-order certificate without selecting windows or witnesses."""
import json, hashlib, sys
from pathlib import Path
from collections import Counter

def check(p):
    if not p: raise ValueError("certificate check failed")
class I(tuple):
    def __new__(cls,l,u=None):
        if u is None: l,u=l
        check(type(l) is int and type(u) is int and l<=u)
        return tuple.__new__(cls,(l,u))
    def __add__(a,b): return I(a[0]+b[0],a[1]+b[1])
    def __neg__(a): return I(-a[1],-a[0])
    def __sub__(a,b): return a+-b
    def __mul__(a,b):
        t=[x*y for x in a for y in b]
        return I(min(t),max(t))
    def times(a,k): return a*I(k,k)
    def square(a):
        h=max(x*x for x in a)
        return I(0 if a[0]<=0<=a[1] else min(x*x for x in a),h)
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
def minus(a,b): return (a[0]-b[0],a[1]-b[1])
def cmul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a): return a[0].square()+a[1].square()
def vm(a,k): return tuple(x.times(k) for x in a)
def cpow(a,n):
    b=(1,0)
    while n:
        if n&1:b=cmul(a,b)
        n>>=1
        a=cmul(a,a)
    return b

def replay(path):
    raw=Path(path).read_bytes(); p=json.loads(raw)
    n=p["n"]; S=p["scale"]; K=p["K"]; lo=p["lo"]; hi=p["hi"]
    check(n>=7 and n%2==1 and 0<=lo<=hi<=K and K>0 and S>0)
    table=[tuple(map(I,w)) for w in p["table"]]
    check(len(table)==n+1 and table[0]==(I(S,S),I(0,0)))
    x=lambda t: K*K-t*t
    y=lambda t: 2*K*t
    den=lambda t: K*K+t*t
    check(cpow((x(lo),y(lo)),n)[1]<0<cpow((x(hi),y(hi)),n)[1])
    u,v=table[1]
    check(u[0]*den(hi)<=S*x(hi) and S*x(lo)<=u[1]*den(lo))
    check(v[0]*den(lo)<=S*y(lo) and S*y(hi)<=v[1]*den(hi))
    for j in range(n):
        for got,out in zip(cmul(table[j],table[1]),vm(table[j+1],S)):
            check(out[0]<=got[0]<=got[1]<=out[1])
    check(table[n][0][0]>0 and all(table[j][0][1]<S for j in range(1,n)))
    def half(j):
        x,y=table[((n+1)//2*j)%n]
        return (-x,-y) if j%2 else (x,y)
    check(all(half(j+1)[0][1]<half(j)[0][0] for j in range(n)))
    check(half(3)[0][0]>0 and all(half(j)[1][0]>0 for j in range(1,n)))
    keys={}; positions=0
    check(len(p["cuts"])==n//2)
    for d,row in enumerate(p["cuts"],1):
        check(len(row)==n//2+1-d)
        for e,(l,m,k,h) in enumerate(row,d):
            parity=(d+e)%2; t=(n-parity)//2+1; positions+=t
            check(0<=l<=m<=k<=h<=t)
            X,R=vm(half(d),2); Y,Q=vm(half(e),2)
            check(X[0]>0 and Y[0]>0 and R[0]>=0 and Q[0]>=0)
            def dbox(i):
                return (X.square()+Y.square()).times(S)-X*Y*half(parity+2*i)[0].times(2)
            gap_steps = 3 if d == (n+1)//4 else 2
            def power(i):
                distance = dbox(i)
                angular_factor = (I(S,S) + half(gap_steps)[0]).times(2)
                return distance*R.square()*angular_factor - (distance+(R.square()-Q.square()).times(S)).square()
            if l:check(dbox(l-1)[1]<(Q-R).square().times(S)[0])
            if h!=t:check((Q+R).square().times(S)[1]<dbox(h)[0])
            if m!=k:check(power(m)[0]>0 and power(k-1)[0]>0)
            for i in list(range(l,m))+list(range(k,h)):
                j=parity+2*i; s=((j+d-e)//2)%n
                keys[d,e,i]=([0,d],sorted([s,(s+e)%n]))
    check(positions==p["positions"])
    def grid_power(A,B,z):
        flip,j=z
        check(type(flip) is bool and 0<=j<n)
        a,b=A[::-1] if flip else A
        check(j!=b)
        a,b,e=(table[k] for k in (a,b,j))
        c,d=map(table.__getitem__,B)
        v=minus(a,b); vc=(v[0],-v[1])
        foot=minus(vm(plus(a,b),S**2),cmul(vc,cmul(b,e)))
        return norm(minus(foot,vm(plus(c,d),S**2)))-norm(vm(minus(c,d),S**2))
    def blocker(A,B,C):
        a,b=map(table.__getitem__,A); c,d=map(table.__getitem__,B); x,y=map(table.__getitem__,C)
        r=norm(minus(a,b)); s=norm(minus(c,d)); t=norm(minus(x,y))
        u=minus(plus(c,d),plus(a,b)); v=minus(plus(x,y),plus(a,b))
        ds=norm(u); j=ds+r-s
        g=ds*(r+norm(v)-t)-j*(u[0]*v[0]+u[1]*v[1])
        h=u[0]*v[1]-u[1]*v[0]
        return g.square()-(ds*r.times(4)-j.square())*h.square()
    classes=Counter()
    for d,e,i,A,B,kind,w in p["cases"]:
        check(keys.pop((d,e,i))==(A,B))
        classes[kind]+=1
        if kind=="identical":check(A==B and w is None)
        elif kind=="disjoint":
            a,b=map(table.__getitem__,A); c,d=map(table.__getitem__,B)
            r,s=norm(minus(a,b)),norm(minus(c,d))
            check((r*s.times(4)-(r+s-norm(minus(plus(a,b),plus(c,d)))).square())[1]<0)
        elif kind in ("gridLeft","gridRight"):
            if kind=="gridRight":A,B=B,A
            check(grid_power(A,B,w[0])[1]<0<grid_power(A,B,w[1])[0])
        elif kind=="third":
            check(0<=w[0]<w[1]<n)
            check(blocker(A,B,w)[1]<0)
        else: raise ValueError("unresolved or unknown residual type")
    check(not keys)
    print(n,positions,dict(classes),hashlib.sha256(raw).hexdigest(), "PASS")

for path in sys.argv[1:]: replay(path)
