from fractions import Fraction as F
from pairdata import group_range

def dot_range(R,sh,t,u,ss,uu):
    tq,s,_=t;uq,z,_=u
    x=s[-1];y=z[-1]
    center=x*y/R;cap=(3-tq-x*x/R)*(3-uq-y*y/R)
    out={}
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
                    v=bit-zz-center
                    if v*v<=cap:
                        ml,mh=out.get((v,bit),(10000,-1))
                        out[v,bit]=min(ml,lo),max(mh,hi)
    return out

