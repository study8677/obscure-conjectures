"""Independent exact row replays from triangular pulse widths and divisor blocks."""
import argparse
from math import isqrt

def from_divisors(D):
    result=[]
    last=0
    for d in D:
        if d>2*last:result.append(0)
        result[-1]+=d%2
        last=d
    return result

def from_pulses(n):
    r=(isqrt(8*n+1)-1)//2
    v=0
    width=[]
    for k in range(1,r+1):
        if (n-k*(k+1)//2)%k==0:
            v+=1 if k%2 else -1
        width.append(v)
    result=[]
    last=0
    for w in width+width[::-1]:
        if w>0:
            if last==0:result.append(0)
            result[-1]+=max(w-last,0)
        last=w
    return result

def from_events(n,D):
    r=(isqrt(8*n+1)-1)//2
    # Sweep only changed columns on the full mirrored profile.
    E={1:0,2*r+1:0}
    for d in D:
        if d>r:break
        E[d]=E.get(d,0)+1
        E[2*r+2-d]=E.get(2*r+2-d,0)-1
        if 2*d<=r:
            E[2*d]=E.get(2*d,0)-1
            E[2*r+2-2*d]=E.get(2*r+2-2*d,0)+1
    result=[]
    w=0
    for j,delta in sorted(E.items()):
        if delta>0:
            if w==0:result.append(0)
            result[-1]+=delta
        w+=delta
        assert w>=0
    assert w==0
    return result

def run(N,f):
    D=[[] for _ in range(N+1)]
    for d in range(1,N+1):
        for n in range(d,N+1,d):D[n].append(d)
    central=multi=0
    for n in range(1,N+1):
        a=from_divisors(D[n])
        b=from_events(n,D[n])
        assert a==b,(n,a,b)
        if n<=f:
            c=from_pulses(n)
            assert a==c,(n,a,c)
        central+=len(a)%2
        multi+=len(a)>1
    print(f'{N} divisor/event rows; {min(N,f)} raw periodic A237048 rows; {multi} multipart rows; {central} odd-length rows')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--through',type=int,default=200000)
    p.add_argument('--pulses',type=int,default=15000)
    a=p.parse_args()
    run(a.through,a.pulses)
