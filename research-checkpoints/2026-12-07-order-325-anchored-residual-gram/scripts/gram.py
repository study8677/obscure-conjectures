from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
from math import comb
import json
from collections import Counter
from itertools import combinations
from math import prod

def data(key,source,model,signature_stats,bit_range,pair_dots):
    c=tuple(map(int,key.split(',')))
    A,r,d,T,S,sh,R=model(c)
    N=len(T);sizes=[];hh=[]
    for l in S:
        p=[signature_stats(sh,sig)for sig in l];k={i for i,j in p}
        assert len(k)==1
        sizes.append(k.pop());hh.append(max(j for i,j in p))
    E=[-1]*N
    for i,j in combinations_with_replacement(range(N),2):
        _,z=bit_range(R,sh,T[i],T[j],S[i],S[j])
        if z is not None:E[i]=max(E[i],z[1]);E[j]=max(E[j],z[1])
    I=[i for i in range(N)if sizes[i]<=36 and hh[i]+(36-sizes[i])*E[i]+comb(36-sizes[i],2)>=(684+sizes[i])//2]
    probes,_=json.loads((source/'certificates'/f'{key}.json').read_text())
    L={i:b for i,b,_ in probes}
    V=[i for i in range(len(I)) if L.get(i,1)]
    M=sorted(i for i,b in L.items()if b)
    D={(i,j):tuple(sorted(pair_dots(R,sh,T[I[i]],T[I[j]],S[I[i]],S[I[j]]),key=lambda x:(abs(x),x)))for i,j in combinations_with_replacement(V,2)}
    diag={i:3-T[I[i]][0]-T[I[i]][1][-1]**2/R for i in V}
    return V,M,D,diag

def search(bag,D,diag,cutoff=15000):
    if len(bag)<2:return True,0
    def dom(a,b):return D[min(a,b),max(a,b)]
    if any(not dom(a,b) for a,b in combinations(bag,2)):return False,0
    if any(diag[a]<0 for a in bag):return False,0
    # Choose next a with the cheapest cumulative pair domain.
    tail=list(bag);order=[]
    while tail:
        if not order:
            ix=min(range(len(tail)),key=lambda i:prod(len(dom(tail[i],tail[j]))for j in range(len(tail))if j!=i))
        else:
            ix=min(range(len(tail)),key=lambda i:prod(len(dom(tail[i],j))for j in order))
        order.append(tail.pop(ix))
    nodes=0
    class Limit(Exception):pass
    def add(L,P):
        nonlocal nodes
        k=len(P)
        if k==len(order):return True
        def assign(j,coeff,rem):
            nonlocal nodes
            nodes+=1
            if nodes>cutoff:raise Limit
            if j==k:return add(L+[coeff],P+[rem])
            v=sum(P[i]*coeff[i]*L[j][i]for i in range(j))
            if P[j]==0:
                if v in dom(order[j],order[k]):return assign(j+1,coeff+[F(0)],rem)
                return False
            for x in dom(order[j],order[k]):
                q=x-v
                r=rem-q*q/P[j]
                if r>=0 and assign(j+1,coeff+[q/P[j]],r):return True
            return False
        return assign(0,[],diag[order[k]])
    try:return add([],[]),nodes
    except Limit:return None,nodes

