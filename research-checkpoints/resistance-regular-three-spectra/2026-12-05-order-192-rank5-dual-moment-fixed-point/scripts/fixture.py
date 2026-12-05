"""Independent exact checks of sampled moment-screen rows."""
import json,sys
from collections import defaultdict
from itertools import product,zip_longest
from math import isqrt
from certify_frames import data,det,ip

def closed(raw):
    G,d,V,W=data('192_21_22_5',raw)
    A=[[(-1)**(i+j)*det([x[:j]+x[j+1:] for k,x in enumerate(G) if k!=i])
        for j in range(5)] for i in range(5)]
    Q=[tuple(ip(a,v) for a in A) for v in V]
    cap=[]
    for j,v in enumerate(V):
        n=8 if W[j] else 4
        c=240*n-ip(v,v)
        if c<0:return True
        cap.append(c//(n*n))
    Z=[tuple(x%d for x in v) for v in Q]
    classes=defaultdict(list)
    for j,z in enumerate(Z):
        if j<5 or cap[j]:classes[z].append(j)
    zero=(0,)*5;seen={frozenset([zero])}; todo=list(seen); maximal=[]
    for H in todo:
        extended=False
        for h,ids in classes.items():
            if h in H or any(ip(v,V[ids[0]])%d for v in H):continue
            K=H
            while True:
                T=K|{tuple((x+y)%d for x,y in zip(g,h)) for g in K}
                if T==K:break
                K=T
                if len(K)**2>d:break
            if d%(len(K)**2):continue
            extended=True
            if K not in seen:seen.add(K);todo.append(K)
        if not extended:maximal.append(H)
    candidates=[]
    for p in product(*(range(-isqrt((61*G[i][i]-1)//60),isqrt((61*G[i][i]-1)//60)+1) for i in range(5))):
        if not any(p) or next(x for x in p if x)<0:continue
        q=ip(p,[ip(a,p) for a in A])
        if 60*q<61*d:
            candidates.append((p,q,tuple(ip(p,v) for v in Q)))
    def valid(J,z,totals,sg):
        i0=[0]*5;i1=[0]*5;c0=[0]*5;c1=[0]*5
        for j in J:
            v=z[j]//d
            if sg==-1:v=-v
            if v not in (-1,0,1) and not (sg and v==2):
                if j<5:return False
                continue
            k=v+2
            (i1 if W[j] else i0)[k]+=int(j<5)
            (c1 if W[j] else c0)[k]+=cap[j]
        lo=hi=0
        for k,t in enumerate(totals):
            a=max(i0[k],t-i1[k]-c1[k],int(bool(sg) and k==4))
            b=min(i0[k]+c0[k],t-i1[k])
            if a>b:return False
            lo+=a;hi+=b
        return lo<=84<=hi
    for H in maximal:
        J=[j for j,z in enumerate(Z) if z in H and (j<5 or cap[j])]
        directions=[(q,z) for p,q,z in candidates if all(ip(p,g)%d==0 for g in H)]
        gone=set()
        for q,z in directions:
            if q!=d:
                gone.update(j for j in J if abs(z[j])==2*d)
        if any(j<5 for j in gone):continue
        J=[j for j in J if j not in gone]
        excluded=False
        while True:
            size=len(J)
            for q,z in directions:
                if any(z[j]%d for j in J):raise AssertionError('integer pairing')
                if 240*q%(2*d):
                    excluded=True;break
                M=240*q//d
                if q!=d:
                    if M>192 or not valid(J,z,[0,M//2,192-M,M//2,0],0):
                        excluded=True;break
                else:
                    signs={sg:any(valid(J,z,[0,120-a,3*a-48,120-3*a,a],sg)
                                  for a in range(16,41)) for sg in (1,-1)}
                    if not any(signs.values()):
                        excluded=True;break
                    gone={j for j in J if z[j] in (-2*d,2*d) and not signs[z[j]//(2*d)]}
                    if any(j<5 for j in gone):
                        excluded=True;break
                    J=[j for j in J if j not in gone]
            if excluded or size==len(J):break
        if excluded:continue
        C=[sum(cap[j] for j in J if W[j]==v) for v in (0,1)]
        if C[0]>=84-W[:5].count(0) and C[1]>=108-W[:5].count(1):return False
    return True

if __name__=='__main__':
    n=0
    with open(sys.argv[1]) as rows, open(sys.argv[2]) as decisions:
        for i,(raw,expected) in enumerate(zip_longest(rows,decisions)):
            assert raw is not None and expected is not None
            j,label=expected.split()
            assert int(j)==i and label in ('CLOSED','KEEP')
            assert closed(raw)==(label=='CLOSED'),(i,label)
            n+=1
    print(n,'independent exact fixture decisions agree')
