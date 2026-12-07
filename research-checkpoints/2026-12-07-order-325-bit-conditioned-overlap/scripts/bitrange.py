from fractions import Fraction as F
from pairdata import group_range

def bit_range(R,sh,t,u,ss,uu):
    tq,s,_=t;uq,z,_=u
    x=s[-1];y=z[-1]
    center=x*y/R
    cap=(3-tq-x*x/R)*(3-uq-y*y/R)
    minima=[10000,10000];maxima=[-1,-1]
    for A in ss:
        for B in uu:
            q={F(0):(0,0)}
            for (i,_),a,b in zip(sh,A,B,strict=True):
                pp={}
                for zz,(lo,hi) in q.items():
                    for w,(j,k) in group_range(i,a,b):
                        ml,mh=pp.get(zz+w,(10000,-1))
                        pp[zz+w]=min(ml,lo+j),max(mh,hi+k)
                q=pp
            for zz,(lo,hi) in q.items():
                for bit in (0,1):
                    if (bit-zz-center)**2<=cap:
                        minima[bit]=min(minima[bit],lo)
                        maxima[bit]=max(maxima[bit],hi)
    return tuple((a,b) if b>=0 else None for a,b in zip(minima,maxima,strict=True))

def combined(zz,d,B,lo,hi,i):
    tests=set()
    def upper(interval,k):
        return k*interval[int(k>=0)] if interval is not None else None
    for l,m in [(-1,0),(-1,1),(-1,2),(1,0),(1,1),(1,2)]:
        req=l*(lo if l>=0 else hi)+m*B
        base=[];delta=[]
        for non,ed in zz:
            a=upper(non,l);c=upper(ed,l+m)
            if a is None:a=c
            if c is None:c=a
            if a is None:a=c=0
            base.append(a);delta.append(c-a)
        for t in set(delta)|{0}:
            v=tuple(a+max(0,w-t) for a,w in zip(base,delta,strict=True))
            r=req-d*t+v[i]
            tests.add((v,r))
    return sorted(tests)
