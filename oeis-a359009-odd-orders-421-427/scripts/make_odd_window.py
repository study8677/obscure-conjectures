#!/usr/bin/env python3
"""Generate exact integer certificates for an odd-order diameter-circle arrangement."""
from decimal import Decimal as D, getcontext
from pathlib import Path
from functools import lru_cache
getcontext().prec=85
import argparse,hashlib,json,tempfile
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("order",type=int)
p.add_argument("--scale-exp",type=int,default=28,help="power of ten for interval scale")
p.add_argument("--denom-exp",type=int,default=43,help="power of ten for the rational bracket denominator")
p.add_argument("--out",type=Path)
p.add_argument("--complete",action="store_true",help="refuse to write a packet with unresolved cases")
args=p.parse_args()
n=args.order
if n<7 or n%2==0:
    p.error("the order must be odd and at least 7")
if not 10<=args.scale_exp<=35 or not args.scale_exp+2<=args.denom_exp<=60:
    p.error("use 10 <= scale-exp <= 35 and scale-exp+2 <= denom-exp <= 60")
scale=10**args.scale_exp
K=10**args.denom_exp
pi=D('3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628')
a=pi/n
sin,cos,s,c=a,D(1),a,D(1)
for k in range(1,100):
    s*=-(a*a)/((2*k)*(2*k+1))
    c*=-(a*a)/((2*k-1)*(2*k))
    sin+=s
    cos+=c
lo=int(D(K)*sin/cos); hi=lo+1
def require(x):
    if not x: raise RuntimeError('integer certificate check failed')
def zpow(z,n):
    r=(1,0)
    while n:
        if n%2: r=(r[0]*z[0]-r[1]*z[1],r[0]*z[1]+r[1]*z[0])
        z=(z[0]*z[0]-z[1]*z[1],2*z[0]*z[1])
        n//=2
    return r
nx=lambda t: K*K-t*t
ny=lambda t: 2*K*t
dn=lambda t: K*K+t*t
require(zpow((nx(lo),ny(lo)),n)[1]<0<zpow((nx(hi),ny(hi)),n)[1])
def up(a,b):return -((-a)//b)
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[1],-a[0])
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    a0,a1=a; b0,b1=b
    w=(a0*b0,a0*b1,a1*b0,a1*b1)
    return min(w),max(w)
def sq(a):
    x,y=a[0]**2,a[1]**2
    return (0 if a[0]<=0<=a[1] else min(x,y),max(x,y))
def va(a,b):return add(a[0],b[0]),add(a[1],b[1])
def vs(a,b):return sub(a[0],b[0]),sub(a[1],b[1])
def vc(a):return a[0],neg(a[1])
def vm(a,b):return sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))
def sc(s,v):return (mul((s,s),v[0]),mul((s,s),v[1]))
def nq(a):return add(sq(a[0]),sq(a[1]))
def dt(a,b):return add(mul(a[0],b[0]),mul(a[1],b[1]))
def cr(a,b):return sub(mul(a[0],b[1]),mul(a[1],b[0]))
def cs(k,i):return (k,i)
table=[((scale,scale),(0,0)),((scale*nx(hi)//dn(hi),up(scale*nx(lo),dn(lo))),
                              (scale*ny(lo)//dn(lo),up(scale*ny(hi),dn(hi))))]
for _ in range(1,n):
    table.append(tuple((a//scale,up(b,scale)) for a,b in vm(table[-1],table[1])))
require(all(r[0][1]<scale for r in table[1:n]) and table[n][0][0]>0)

@lru_cache(maxsize=n+1)
def phase(j):
    v=table[(((n+1)//2)*j)%n]
    return tuple(neg(x) for x in v) if j%2 else v
require(all(phase(j+1)[0][1]<phase(j)[0][0] for j in range(n)))
require(all(0<phase(j)[1][0] for j in range(1,n)) and 0<phase(3)[0][0])
def disc(A,B):
    a,b=(table[j] for j in A)
    c,d=(table[j] for j in B)
    r=nq(vs(a,b)); s=nq(vs(c,d)); D=nq(vs(va(a,b),va(c,d)))
    return sub(mul((4,4),mul(r,s)),sq(sub(add(r,s),D)))
def grid(A,B,rev,j):
    a,b=(table[k] for k in (A[::-1] if rev else A))
    c,d=(table[k] for k in B)
    v=vs(sc(scale*scale,va(a,b)),vm(vc(vs(a,b)),vm(b,table[j])))
    return sub(nq(vs(v,sc(scale*scale,va(c,d)))),nq(sc(scale*scale,vs(c,d))))
def third(A,B,C):
    a,b=(table[j] for j in A)
    c,d=(table[j] for j in B)
    x,y=(table[j] for j in C)
    U=vs(va(c,d),va(a,b)); V=vs(va(x,y),va(a,b))
    r=nq(vs(a,b)); s=nq(vs(c,d)); t=nq(vs(x,y))
    D=nq(U); J=sub(add(D,r),s); K=sub(mul((4,4),mul(D,r)),sq(J))
    g=sub(mul(D,sub(add(r,nq(V)),t)),mul(J,dt(U,V)))
    return sub(sq(g),mul(K,sq(cr(U,V))))
def first_true(lo,hi,P):
    while lo<hi:
        mid=(lo+hi)//2
        if P(mid): hi=mid
        else: lo=mid+1
    return lo

def window(d,e):
    px,ry=phase(d); qx,sy=phase(e)
    p,q,r,s=[mul((2,2),v) for v in (px,qx,ry,sy)]
    require(p[0]>0 and q[0]>0 and r[0]>=0 and s[0]>=0)
    ip=(d+e)%2; t=(n-ip)//2+1; S=(scale,scale)
    dsum=mul(S,add(sq(p),sq(q))); dcoef=mul((2,2),mul(p,q))
    L=mul(S,sq(sub(s,r))); U=mul(S,sq(add(s,r))); J=mul(S,sub(sq(r),sq(s)))
    C=3 if d==(n+1)//4 else 2
    G=mul((2,2),mul(sq(r),add(S,phase(C)[0])))
    def db(i): return sub(dsum,mul(dcoef,phase(ip+2*i)[0]))
    l=first_true(0,t,lambda i:L[0]<=db(i)[1])
    h=first_true(l,t,lambda i:U[1]<db(i)[0])
    require(l==0 or db(l-1)[1]<L[0])
    require(h==t or U[1]<db(h)[0])
    ge=lambda i: (lambda v:sub(mul(v,G),sq(add(v,J)))[0]>0)(db(i))
    # A proposed midpoint is only a search hint. The exact sign and
    # endpoint replay carry the proof, not the internal search.
    # Midpoint D=(G-2J)/2; db gives twice its midpoint via sum.
    threshold=(G[0]+G[1])//2-(J[0]+J[1])
    if l<h:
        c=first_true(l,h,lambda i:sum(db(i))>=threshold)
        w=next((i for i in (c,c-1,c+1,c-2,c+2) if l<=i<h and ge(i)),None)
        if w is None:
            good=[i for i in range(l,h) if ge(i)]
            m,k=(good[0],good[-1]+1) if good else (l,l)
        else:
            m=first_true(l,w,ge)
            k=first_true(w,h,lambda i:not ge(i))
            require(m<k and ge(m) and ge(k-1))
    else:
        m=k=l
    return l,m,k,h
def signs(A,B):
    low=high=None
    for rev in (False,True):
        for j in range(n):
            if j==A[int(not rev)]: continue
            l,h=grid(A,B,rev,j)
            if low is None and h<0: low=[rev,j]
            if high is None and l>0: high=[rev,j]
            if low is not None and high is not None: return [low,high]
def residual(A,B):
    if A==B:return ["identical",None]
    if disc(A,B)[1]<0:return ["disjoint",None]
    for name,X,Y in (("gridLeft",A,B),("gridRight",B,A)):
        g=signs(X,Y)
        if g is not None:return [name,g]
    for x in range(n):
        for y in range(x+1,n):
            if third(A,B,(x,y))[1]<0:return ["third",[x,y]]
    return ["unresolved",None]
allrows=[]; cases=[]; total=0
for d in range(1,n//2+1):
    w=[]
    for e in range(d,n//2+1):
        l,m,k,h=window(d,e); w.append([l,m,k,h]); total+=(n-(d+e)%2)//2+1
        for i in list(range(l,m))+list(range(k,h)):
            j=(d+e)%2+2*i; b=((j+d+2*n-e)//2)%n
            A=(0,d); B=tuple(sorted((b,(b+e)%n)))
            cases.append([d,e,i,A,B,*residual(A,B)])
    allrows.append(w)
from collections import Counter
raw=(json.dumps({"n":n,"scale":scale,"K":K,"lo":lo,"hi":hi,"table":table,"cuts":allrows,"cases":cases,"positions":total},separators=(',',':'))+"\n").encode()
if args.complete and any(row[-2]=="unresolved" for row in cases):
    raise RuntimeError("a residual case has no strict witness at this precision")
dst=args.out or Path(f"odd{n}-windows.json")
with tempfile.NamedTemporaryFile(mode="wb",dir=dst.parent,prefix=".window-",delete=False) as f:
    partial=Path(f.name)
    f.write(raw)
partial.replace(dst)
print(n,total,len(cases),Counter(x[-2] for x in cases),hashlib.sha256(raw).hexdigest())
