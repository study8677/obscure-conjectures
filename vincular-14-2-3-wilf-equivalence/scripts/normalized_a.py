#!/usr/bin/env python3
"""Alternative A frontier with gaps containing previously visited values."""
from functools import cache
from sys import argv

@cache
def count(m,q,g,h):
    # g bit j (1<=j<m): the gap before free rank j contains a used value.
    # h: some used value strictly between previous value and the first larger free rank.
    if not m:return 1
    out=0
    for x in range(m):
        if x>q and (h or g & (((1<<x)-1)^((1<<(q+1))-1))):
            continue
        low=g&((1<<x)-1)
        high=(g>>(x+2))<<(x+1)
        newbits=low|high|((1<<x) if 0<x<m-1 else 0)
        newh=bool(g&(1<<(x+1)))
        out+=count(m-1,x,newbits,newh)
    return out

if __name__=='__main__':
    end=int(argv[1]) if len(argv)>1 else 15
    for n in range(1,end+1):
        ans=sum(count(n-1,i,((1<<i) if 0<i<n-1 else 0),False) for i in range(n))
        print(n,ans,flush=True)
