"""Exact necessary population moments for rank-two integral spectral projectors."""
from itertools import product
from math import gcd,isqrt
import ast,re,sys

def moments_of_basis(a,b,p,S,lo,hi):
    D=a*b-p*p
    assert D>0
    profiles=[]
    for q in (a,b):
        sx,tx=isqrt(a*q),isqrt(b*q)
        L=[(s,t) for s in range(-sx,sx+1) for t in range(-tx,tx+1)
           if b*s*s-2*p*s*t+a*t*t==D*q]
        assert L
        profiles.append(L)
    for v,w in [(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1),(1,-2),(2,-1)]:
        target=S*(v*v*a+2*v*w*p+w*w*b)
        # Both chosen basis vertices must occur and contribute these terms.
        want=target-(v*a+w*p)**2-(v*p+w*b)**2
        dist=[]
        for cnt,P in zip((lo-1,hi-1),profiles):
            values=sorted({(v*s+w*t)**2 for s,t in P})
            want-=cnt*values[0]
            dist.append((cnt,[x-values[0] for x in values]))
        if not 0<=want<=sum(cnt*L[-1] for cnt,L in dist):
            return ('BOUNDS',v,w,target)
        g=0
        for cnt,L in dist:
            if cnt:
                g=gcd(g,*L)
        if g and want%g:
            return ('CONGRUENCE',v,w,target)
        if g:
            want//=g
            dist=[(cnt,[x//g for x in L]) for cnt,L in dist]
        # Each possible value may be used repeatedly; truncating above want is
        # sound since all the normalized values are nonnegative.
        m=(1<<(want+1))-1
        bits=1
        for cnt,L in dist:
            for _ in range(cnt):
                cur=0
                for q in L:
                    if q<=want:cur |= bits<<q
                bits=cur&m
        if not ((bits>>want)&1):
            return ('SUMSET',v,w,target)
    return None

def screen(n,d,e,root,ms,H):
    for i,j in enumerate(root):
        if ms[i]!=2:continue
        x,y=[j for k,j in enumerate(root) if k!=i]
        den=(j-x)*(j-y);sgn=(den>0)-(den<0)
        A=x+y;B=x*y;g=gcd(B,n);F=n//g
        a,b=[sgn*(F*(v*v+v-A*v+B)-B//g) for v in (d,e)]
        if min(a,b)<=0:continue
        S=F*abs(den)
        allcert=[]
        for p in range(-isqrt(a*b-1),isqrt(a*b-1)+1):
            D=a*b-p*p
            rem=D
            while (g0:=gcd(rem,S))>1:
                rem//=g0
            root0=isqrt(rem)
            if root0*root0!=rem:
                allcert.append((p,('SQUARE_CLASS',D,rem)))
                continue
            found=moments_of_basis(a,b,p,S,n-H,H)
            if found is None:break
            allcert.append((p,found))
        else:
            return j,(a,b,S),allcert
    return None
if __name__=='__main__':
    for line in open(sys.argv[1]):
        k=line.split(') ',1)
        if not line.endswith('RETAIN\n'):continue
        n,d,e,r,ms,H=ast.literal_eval(k[0]+')')
        v=screen(n,d,e,r,ms,H)
        print((n,d,e,r,ms,H),v or 'RETAIN',flush=True)
