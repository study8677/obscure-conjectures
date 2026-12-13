"""Untrusted cap-rectangle and recursive block proposals for Lean."""
from pathlib import Path
import json,sys
from math import isqrt

S=2**48

def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def neg(a):return -a[1],-a[0]
def mul(a,b):
    t=[x*y for x in a for y in b]
    return min(t)//S,-((-max(t))//S)
def sq(a):
    l,h=mul(a,a)
    return max(l,0),h
def va(a,b):return add(a[0],b[0]), add(a[1],b[1])
def vs(a,b):return sub(a[0],b[0]), sub(a[1],b[1])
def vq(a):return neg(a[1]),a[0]
def vd(a,b):return add(mul(a[0],b[0]),mul(a[1],b[1]))
def nn(a):return add(sq(a[0]),sq(a[1]))
def vh(a,b):
    def h(x,y):return min(x[0],y[0]),max(x[1],y[1])
    return h(a[0],b[0]),h(a[1],b[1])
def sqrt_up(a):
    z=isqrt(S*a[1])
    return z+(z*z<S*a[1])
def verify(n,base,large,boxes):
    a,b=map(boxes.__getitem__,base)
    c,d=map(boxes.__getitem__,large)
    R=nn(vs(d,c)); r=nn(vs(b,a))
    C=va(a,b)
    W=vs(C,va(c,d)); J=vq(W); N=nn(W)
    H2=sub(sub(R,N),r)
    # The auxiliary h0 is a rational lower bound for h.  Use it for the y radius too.
    h0=H2[0]//2
    nr=mul(N,r)
    x=(h0,sqrt_up(nr))
    y1=sqrt_up(sub(nr,sq((h0,h0))))
    y=(-y1,y1)
    def calc(p,q):
        T=vs(C,va(p,q)); rad2=nn(vs(q,p))
        L=add(x,vd(W,T)); M=add(y,vd(J,T))
        return sub(add(sq(L),sq(M)),mul(N,rad2))
    def hull(a,b):
        V=boxes[a]
        for p in boxes[a+1:b]:V=vh(V,p)
        return V
    failures=[]; leaves=[]
    # One circle endpoint fixed; group consecutive second endpoints.  This
    # checklist does not use cos or floating point operations.
    for i in range(n):
        j=i+1
        while j<n:
            if (i,j) in (base,large):
                leaves.append((i,j,j+1,0));j+=1;continue
            L=calc(boxes[i],boxes[j])
            sign=1 if L[0]>0 else -1 if L[1]<0 else 2
            if sign==2:
                failures.append((i,j,L));j+=1;continue
            e=j+1
            while e<n and (i,e) not in (base,large):
                temp=calc(boxes[i],hull(j,e+1))
                if (sign==1 and temp[0]<=0) or (sign==-1 and temp[1]>=0):break
                e+=1
            leaves.append((i,j,e,sign))
            j=e
    datum=dict(n=n,base=base,large=large,x=x,y=y,h0=h0,N=N,H2=H2,r=r,R=R,failures=failures,leaves=leaves)
    return datum
if __name__=='__main__':
    boxes=json.loads(Path(sys.argv[1]).read_text())['235']['tape']
    datum=verify(235,(0,2),(18,140),boxes)
    print(json.dumps(datum,separators=(',',':')))
