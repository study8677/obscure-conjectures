import json
import sys
from math import comb,isqrt
from fractions import Fraction as F
for ln in open(sys.argv[1]):
    ((n,lo,hi,(a,b,c),(ma,mb,mc),nh),status,*_)=json.loads(ln)
    if status!='RETAIN' or c-hi!=2:continue
    z=F(b*c,n)
    bl,bh=[d*d+d-(b+c)*d+b*c-z for d in [lo,hi]]
    if min(bl,bh)<0:continue
    r2=bl*bh
    # Maximum mixed common neighbors w has B_ij=w-mix_offset.
    mix_offset=lo+hi-b-c+z
    w=next(w for w in range(hi,-1,-1) if (w-mix_offset<=0 or (w-mix_offset)**2<=r2))
    cost=bh+mix_offset-w
    if cost<=0:continue
    kmax=min(hi,int(a*bh//cost))
    if hi-kmax<=28:continue
    base=hi-kmax
    thresh=(base+3)//2
    cap=max(int(2*hi-b-c+z+bh)+2,int(z+bh)+2)
    cubic=(a+b+c)*(hi*hi+hi)-(a*b+a*c+b*c)*hi+a*b*c*(1-F(1,n))
    T0=F(hi**3+3*hi*hi-cubic,2)
    gaps=[]
    for k in range(kmax+1):
        req=T0-F((hi-lo)*k,2)-w*k
        uppers=[comb(x-1,2)+comb(hi+1-k-x,2)+x-1 for x in range(thresh,(hi+2-k)//2+1)]
        if uppers:gaps.append(req-max(uppers))
    if min(gaps,default=0)<=0 or thresh-1<=c-b:
        continue
    # A small endpoint has no attachments and all its ordinary neighbors
    # are distinct large hosts. Re-evaluate the minimum large weight for
    # each possible number of hosts.
    possible=[]
    for j in range(1,2+ma):
        lower=max(thresh,base+2-j)
        if j*lower<=nh<=j*cap:possible.append(j)
    print(n,(lo,hi),(a,b,c),nh,ma,'mmin/host/threshold',base,cap,thresh,'gap',min(gaps,default=0),'bound',cap*(1+ma),'host counts',possible,'closes',not possible)
