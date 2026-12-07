#!/usr/bin/env python3
"""Independent exact enumeration of the hub and wedge budgets."""
from math import comb

def wedges(n,t):
    if n==0:
        assert t==0
        return 0
    q,r=divmod(t,n)
    return (n-r)*comb(q,2)+r*comb(q+1,2)

for s in (17,19):
    N=38-s
    assert 9*(s+2)<(s-2)**2 and 18<=s+1
    assert all(b*(s+1-b)>3*(s+1) for b in range(4,s-2))
    assert 3*s*(1+2*s)>25*(1+3*s)
    cap=(s-1)*(30-s)//(s-2)
    req=(902+s-1)//2
    maximum=-1
    for d in range(cap+1):
      for u in range(d+1):
        for E in range(comb(d,2)+1):
          for X in range(d*(N-d)+1):
            if wedges(d,2*E)+wedges(N-d,X)+u*(d-1)>(20-s)*comb(d,2)+3*E:
                continue
            T=comb(s-1,2)+2*(N-d)+(s-2)*d+u+E+X+comb(N-d,2)
            maximum=max(maximum,T)
    assert maximum=={17:452,19:439}[s] and maximum<req
    print(f"{s=} {cap=} triangle_max={maximum} required={req}")
