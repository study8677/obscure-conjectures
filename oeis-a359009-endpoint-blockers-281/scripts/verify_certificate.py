#!/usr/bin/env python3
"""Independent exact arithmetic and scope/literal check; standard library only."""
import hashlib
import json
import re
from pathlib import Path

if not __debug__:
    raise RuntimeError("do not disable verification with -O")

root=Path(__file__).resolve().parents[1]
path=root/'certificates'/'odd281-windows.json'
raw=path.read_bytes()
manifest=(root/'SHA256SUMS').read_text().splitlines()
for row in manifest:
    digest,name=row.split('  ')
    assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name
p=json.loads(raw)
n,S,K,l,u=(p[k] for k in ('n','scale','K','lo','hi'))
assert n==281 and S>0 and K>0 and 0<=l<u<=K
vertices=p['table']
assert len(vertices)==n+1 and all(len(w)==2 and all(len(t)==2 and all(type(s) is int for s in t) and t[0]<=t[1] for t in w) for w in vertices)

class I(tuple):
    def __new__(cls,x,y=None): return tuple.__new__(cls,(x,x if y is None else y))
    def __add__(a,b): return I(a[0]+b[0],a[1]+b[1])
    def __neg__(a): return I(-a[1],-a[0])
    def __sub__(a,b): return a+-b
    def __mul__(a,b):
        possible=[x*y for x in a for y in b]
        return I(min(possible),max(possible))
    def sq(a):
        return I(0 if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2),max(a[0]**2,a[1]**2))
    def scale(a,k): return a*I(k)

def vadd(a,b): return (a[0]+b[0],a[1]+b[1])
def vsub(a,b): return (a[0]-b[0],a[1]-b[1])
def cmul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a): return a[0].sq()+a[1].sq()
def power(z,e):
    accum=(1,0)
    while e:
        if e%2: accum=cmul(accum,z)
        z=cmul(z,z); e//=2
    return accum

# Check the exact rational bracket and recurrence, not a decimal root.
X=lambda t: K*K-t*t
Y=lambda t: 2*K*t
D=lambda t: K*K+t*t
assert power((X(l),Y(l)),n)[1]<0<power((X(u),Y(u)),n)[1]
T=[tuple(I(*pair) for pair in v) for v in vertices]
assert T[0]==(I(S),I(0))
a,b=T[1]
assert a[0]*D(u)<=S*X(u) and S*X(l)<=a[1]*D(l)
assert b[0]*D(l)<=S*Y(l) and S*Y(u)<=b[1]*D(u)
for j in range(n):
    for got,box in zip(cmul(T[j],T[1]),T[j+1]):
        assert box[0]*S<=got[0]<=got[1]<=box[1]*S
assert all(T[j][0][1]<S for j in range(1,n)) and T[n][0][0]>0
def eta(j):
    v=T[((n+1)//2*j)%n]
    return (-v[0],-v[1]) if j%2 else v
assert all(eta(j+1)[0][1]<eta(j)[0][0] for j in range(n))
assert all(eta(j)[1][0]>0 for j in range(1,n))

# Match the Lean literal array and the signed witness statement labels.
src=(root/'lean'/'Order281Root.lean').read_text()
for key,value in [('S',S),('K',K),('lo',l),('hi',u)]:
    assert re.findall(rf'(?m)^def {key} : Int := (-?\d+)$',src)==[str(value)]
table=re.search(r'def ar : Array V := #\[(.*?)\n\]',src,re.S)[1]
rows=[[[int(a),int(b)],[int(c),int(d)]] for a,b,c,d in re.findall(r'⟨⟨\((-?\d+)\),\((-?\d+)\)⟩,⟨\((-?\d+)\),\((-?\d+)\)⟩⟩',table)]
assert rows==vertices
A=tuple(p['carrier_a']); B=tuple(p['carrier_b']); W=tuple(p['outside_blocker'])
assert (A,B,W)==((0,9),(24,142),(2,220))
lemma=(root/'lean'/'Order281Complete.lean').read_text()
assert 'def pair : ResidualPair 281 := ⟨0,9,24,142⟩' in lemma
assert 'def outside : ThirdRow 281 := ⟨pair,2,220⟩' in lemma
assert 'x=0 ∨ x=9 ∨ x=24 ∨ x=142' in lemma

a,b=(T[i] for i in A); c,d=(T[i] for i in B)
r=norm(vsub(a,b)); s=norm(vsub(c,d)); U=vsub(vadd(c,d),vadd(a,b))
ds=norm(U); j=ds+r-s
disc=(ds*r).scale(4)-j.sq()
assert disc[0]>0
def cleared_product(C):
    x,y=(T[i] for i in C)
    V=vsub(vadd(x,y),vadd(a,b))
    t=norm(vsub(x,y))
    g=ds*(r+norm(V)-t)-j*(U[0]*V[0]+U[1]*V[1])
    h=U[0]*V[1]-U[1]*V[0]
    return g.sq()-disc*h.sq()
assert cleared_product(W)[1]<0
ends=set(A+B)
pairs={tuple(sorted((i,j))) for i in ends for j in range(n) if i!=j}
assert len(pairs)==1114 and A in pairs and B in pairs
pairs-={A,B}
assert all(cleared_product(C)[0]>0 for C in sorted(pairs))
print("PASS: exact root and Lean literals; strict crossing and outsider; 1112 strict incident products.")
