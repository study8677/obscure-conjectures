#!/usr/bin/env python3
"""Pure-integer verification of an A359009 witness at order 1155.

Reads the supplied exact rational interval data; no trig, floats, Lean, solver,
or search is called. Verifies the generator, crescent, other circles, marks,
and both label orbits. The accompanying proof explains the analytical steps.
"""
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent / "certificates"
N = 1155

def need(condition, message):
    if not condition:
        raise ValueError(message)

def add(x, y):
    return (x[0]+y[0], x[1]+y[1])

def sub(x, y):
    return (x[0]-y[1], x[1]-y[0])

def mul(x, y):
    ends = [a*b for a in x for b in y]
    return (min(ends), max(ends))

def sq(x):
    a,b = x
    return (0 if a <= 0 <= b else min(a*a,b*b), max(a*a,b*b))

def times(x, t):
    need(t>0,"positive interval scale")
    return (x[0]*t,x[1]*t)

def plus(a, b):
    return tuple(add(x,y) for x,y in zip(a,b))

def minus(a, b):
    return tuple(sub(x,y) for x,y in zip(a,b))

def cmul(a, b):
    x,y=a;u,v=b
    return sub(mul(x,u),mul(y,v)),add(mul(x,v),mul(y,u))

def ns(a):
    return add(sq(a[0]),sq(a[1]))

def encl(b, a):
    return all(bl <= al <= ar <= br for (bl,br),(al,ar) in zip(b,a))

def ceil_q(x):
    return -((-x.numerator)//x.denominator)

def ceil_sqrt(x):
    n=isqrt(x.numerator//x.denominator)
    return n if n*n==x else n+1

def cpower(a,k):
    """Exact point powers via binary powering (not the interval recurrence)."""
    z=(1,0)
    def cm(x,y):
        a,b=x;c,d=y
        return (a*c-b*d,a*d+b*c)
    while k:
        if k%2:
            z=cm(z,a)
        a=cm(a,a)
        k//=2
    return z

def verify():
    high=json.loads((BASE/"n1155-root-recurrence.json").read_bytes())
    cert=json.loads((BASE/"n1155-shell-blocks-cert.json").read_bytes())
    rows=high["rows"]; low=cert["root_boxes"]; data=cert["summary"]
    h=high["scale"];k=high["parameter_denom"];g=data["generator_box_scale"]
    l,u=high["bracket"]
    need(high["N"]==data["n"]==N and h>0 and g>0 and 0<l<u<k and 1000*u<3*k,"scales and bracket")
    need(len(rows)==N+1 and len(low)==N,"root table lengths")
    need(rows[0]==[[h,h],[0,0]] and rows[1]==high["seed"],"table origin and generator")
    # Normalized curve is ((k^2-t^2),2kt)/(k^2+t^2).
    def point(t):
        d=k*k+t*t
        return Fraction(k*k-t*t,d),Fraction(2*k*t,d)
    pl,pu=point(l),point(u)
    bounds=((h*pu[0],h*pl[0]),(h*pl[1],h*pu[1]))
    need(encl(rows[1],bounds),"coordinate containment on the parameter bracket")
    need(cpower((k*k-l*l,2*k*l),N)[1]<0<cpower((k*k-u*u,2*k*u),N)[1],
         "exact opposite signs")
    for j,(a,b) in enumerate(zip(rows,rows[1:])):
        need(encl(tuple(times(x,h) for x in b),cmul(a,rows[1])),f"power recurrence {j}")
    need(rows[N][0][0]>0 and all(x[0][1]<h for x in rows[1:N]),"primitive power")
    for j,(a,b) in enumerate(zip(rows,low)):
        need(encl(tuple(times(x,h) for x in b),tuple(times(x,g) for x in a)),f"low grid {j}")

    A=plus(rows[0],rows[22]);B=plus(rows[214],rows[1153]);w=minus(B,A)
    D=ns(w);r=ns(minus(rows[0],rows[22]));R=ns(minus(rows[214],rows[1153]))
    E=sub(add(D,r),R);Mr=mul(D,r)
    need(0<D[0] and 0<r[0]<=r[1]<min(D[0],R[0]) and E[1]<0 and sq(E)[1]<4*Mr[0],
         "admissible cap, two strict crossings")
    m=ceil_sqrt(Fraction(Mr[1],h*h))
    b=ceil_q(Fraction(E[1],2*h))
    y=ceil_sqrt(Fraction(m*m-b*b))
    need(b<0,"negative projected cap")
    n=cmul(w,((-m,b),(-y,y)))
    off=[]
    for q in n:
        v=[Fraction(h*i,j) for i in q for j in D]
        x=min(v)
        off.append((x.numerator//x.denominator,ceil_q(max(v))))
    computed=plus(A,off)
    box=data["physical_cap_box"]
    need(encl(tuple(times(x,h) for x in box),tuple(times(x,g) for x in computed)),
         "physical cap enclosure")
    marks=sub(ns(box),(4*g*g,4*g*g))
    need(marks[0]>0 and list(marks)==data["unit_power_interval"],"all polygon vertices absent")
    cap=tuple(times(x,g) for x in box)

    # The blocks are contiguous and disjoint by the cursor check.  Compute a
    # hull directly from the leaves (independent of the certificate producer).
    def block(lo,hi):
        return tuple((min(q[d][0] for q in low[lo:hi]),max(q[d][1] for q in low[lo:hi]))
                     for d in (0,1))
    odd_shells=cert["stopped_blocks"]
    need(len(odd_shells)==(N-1)//2,"all lengths")
    excluded={(22,0),(216,1153)}
    seen=set();labels=0;checks=0;min_margin=None
    for d, blocks in enumerate(odd_shells,1):
        base=plus(low[0],low[d]);r0=times(ns(minus(low[0],low[d])),g*g)
        cursor=0
        for start,end,sign in blocks:
            need(start==cursor and start<end<=N,"partition of angular positions")
            cursor=end
            if sign==0:
                need(end==start+1 and (d,start) in excluded,"allowed omission")
                seen.add((d,start))
                continue
            q=sub(ns(minus(cap,cmul(block(start,end),base))),r0)
            margin=q[0] if sign==1 else -q[1] if sign==-1 else 0
            need(margin>0,f"foreign carrier {d},{start}:{end}")
            min_margin=margin if min_margin is None else min(min_margin,margin)
            labels+=end-start
            checks+=1
        need(cursor==N,"all rotations")
    need(seen==excluded and labels==N*(N-1)//2-2,"all foreign circles")
    need(checks==data["positive_or_negative_blocks"] and labels==data["expanded_circle_orbits"]
         and min_margin==data["signed_margin_at_scale_10_48"],"certificate summaries")
    def ch(a,b):
        return tuple(sorted((a%N,b%N)))
    S=(0,22); L=(214,1153)
    W=set()
    for j in range(N):
        for reflection in (False,True):
            def act(x):
                return j+22-x if reflection else j+x
            W.add((ch(*map(act,S)),ch(*map(act,L))))
    need(len(W)==2*N,"distinct circle-pair orbit")
    return {"order":N,"proved_digon_lower_bound":len(W),"foreign_circles":labels,
            "strict_angular_blocks":checks,"minimum_scaled_power_margin":min_margin}

if __name__=="__main__":
    print(json.dumps(verify(),sort_keys=True))
