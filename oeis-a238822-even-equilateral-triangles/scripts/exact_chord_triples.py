#!/usr/bin/env python3
"""Closed chord intersections and exact cyclotomic concurrency, integer arithmetic only."""
from argparse import ArgumentParser
from functools import cache
from itertools import combinations
from revision32_data import conjectured

def div_monic(a, b):
    a = list(a)
    q = [0] * (len(a)-len(b)+1)
    for k in range(len(q)-1,-1,-1):
        q[k] = a[k+len(b)-1]
        for j,x in enumerate(b):
            a[k+j] -= q[k]*x
    assert not any(a)
    return tuple(q)

@cache
def cyclo(m):
    p = (-1,) + (0,)*(m-1) + (1,)
    for i in range(1,m):
        if m%i == 0:
            p = div_monic(p,cyclo(i))
    return p

def powers(m):
    p = cyclo(m)
    f = [1] + [0]*(len(p)-2)
    result = []
    for _ in range(m):
        result.append(tuple(f))
        leading = f[-1]
        f = [0] + f[:-1]
        for i,x in enumerate(p[:-1]):
            f[i] -= leading*x
    assert result[0] == tuple(f)
    return result

def cross(m,a,b):
    if set(a)&set(b):
        return True
    u,v=a
    return (0<(b[0]-u)%m<(v-u)%m) != (0<(b[1]-u)%m<(v-u)%m)

def bits(m,P,Q):
    return [sum(1<<i for i,q in enumerate(Q) if cross(m,p,q)) for p in P]

def mask_indices(bits):
    while bits:
        lo=bits & -bits
        yield lo.bit_length()-1
        bits ^= lo

def analyze(n):
    assert n>0 and n%2==0
    m=3*n
    V=powers(2*m)
    candidates=0
    divisions=[0,0,0]
    extra=[]
    for t in (0,1):
        d=list(range(1+(t==0),m,2))
        def endpoints(z):
            return [(((z-e)//2)%m,((z+e)//2)%m) for e in d]
        P,Q,R=[endpoints(t+2*j*n) for j in range(3)]
        PQ,PR,QR=bits(m,P,Q),bits(m,P,R),bits(m,Q,R)
        pairs=[tuple(x+y for x,y in zip(V[h],V[-h])) for h in d]
        bypair={p:i for i,p in enumerate(pairs)}
        assert len(bypair)==len(d)
        for i,m0 in enumerate(PQ):
            for j in mask_indices(m0):
                overlap=PR[i]&QR[j]
                candidates+=overlap.bit_count()
                k=bypair.get(tuple(-x-y for x,y in zip(pairs[i],pairs[j])))
                if k is not None and overlap>>k&1:
                    x,y,z=sorted(d[e]-m//2 for e in (i,j,k))
                    if y==0 and x+z==0:
                        divisions[0]+=1
                    elif z-x==2*n and y == -n-x:
                        divisions[1]+=1
                    else:
                        divisions[2]+=1
                        extra.append((x,y,z))
    assert candidates==(n+1)**3-6
    assert divisions==[3*n+1,6*(n-2),12*(n%10==0)],(n,candidates,divisions,extra)
    if n%10==0:
        a=n//10
        assert sorted(extra)==[(-9*a,3*a,5*a)]*6+[(-5*a,-3*a,9*a)]*6
    ans=(candidates-sum(divisions))*n//2
    assert ans==conjectured(n)
    return candidates, *divisions, ans

if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument("bound",type=int,nargs="?",default=64)
    args=ap.parse_args()
    print("n pairwise_intersecting cancel_pairs two_3_cycles exceptional final")
    for n in range(2,args.bound+1,2):
        print(n,*analyze(n),flush=True)
