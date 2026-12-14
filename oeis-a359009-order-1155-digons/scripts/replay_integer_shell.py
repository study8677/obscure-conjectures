#!/usr/bin/env python3
"""Exact H^3/H^6 integer-polynomial cut test for later Lean transcription."""
import json, hashlib, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent.parent/'certificates'
source=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'normalized-shell-rebuilt.json'
c=json.loads(source.read_bytes())
r=json.loads((ROOT/'n1155-root-recurrence.json').read_bytes())
assert c['scale']==r['scale'] and c['order']==r['N'] and c['first_d']==1 and c['last_d']==577
n=r['N']; H=r['scale']; S=(H,H)
def neg(x):return -x[1],-x[0]
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return add(x,neg(y))
def mult(x,y):
    a=[u*v for u in x for v in y];return min(a),max(a)
def sq(x):
    a,b=x
    return (0 if a<=0<=b else min(a*a,b*b)),max(a*a,b*b)
def sm(k,x):return mult((k,k),x)
def theta(j):
    x,y=map(tuple,r['rows'][(578*j)%1155])
    return (neg(x),neg(y)) if j%2 else (x,y)
cos=[theta(j)[0] for j in range(n+1)]
P=[sm(2,theta(d)[0]) for d in range(578)]
R=[sm(2,theta(d)[1]) for d in range(578)]
P2=[sq(t) for t in P]; R2=[sq(t) for t in R]
cp=add(S,cos[3])
nrow=0;nhigh=0;nlow=0;nmid=0; errors=[]
for d,cuts in enumerate(c['cuts'],1):
    assert len(cuts)==578-d
    for j,(l,m,k,h) in enumerate(cuts):
        e=d+j; f=(d+e)%2; t=(n-f)//2+1
        assert 0<=l<=m<=k<=h<=t
        assert P[d][0]>0 and P[e][0]>0 and R[d][0]>=0 and R[e][0]>=0
        pS=mult(S,add(P2[d],P2[e]));pC=sm(2,mult(P[d],P[e]))
        rl=mult(S,sq(sub(R[e],R[d]))); rh=mult(S,sq(add(R[e],R[d])))
        ds=mult(S,sub(R2[d],R2[e])); coeff=sm(2,mult(R2[d],cp))
        def D(i):return sub(pS,mult(pC,cos[f+2*i]))
        def gap(i):
            g=D(i);return sub(mult(g,coeff),sq(add(g,ds)))
        if l:
            err=D(l-1)[1]>=rl[0];nlow+=1
            if err:errors.append((d,e,"low",l-1))
        if h<t:
            err=D(h)[0]<=rh[1];nhigh+=1
            if err:errors.append((d,e,"high",h))
        if m<k:
            nmid+=1
            if gap(m)[0]<=0:errors.append((d,e,"middle-left",m))
            if gap(k-1)[0]<=0:errors.append((d,e,"middle-right",k-1))
        nrow+=1
result=dict(checked_length_pairs=nrow,low=nlow,high=nhigh,middle=nmid,errors=errors)
print(json.dumps(result,sort_keys=True))
assert not errors, "Needs closed interval repair"
