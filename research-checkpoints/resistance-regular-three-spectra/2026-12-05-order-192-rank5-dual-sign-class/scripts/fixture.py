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
    def ranges(J,cur,z,total,sg):
        mandatory=[[0]*5 for _ in range(2)];capacity=[[0]*5 for _ in range(2)]
        allowed=(-1,0,1,2) if sg else (-1,0,1)
        for i in J:
            v=z[i]//d*(sg or 1)
            if v not in allowed:
                if i<5:return None
                continue
            mandatory[W[i]][v+2]+=i<5
            capacity[W[i]][v+2]+=cur[i]
        l=[];u=[]
        for k,n in enumerate(total):
            a,b=mandatory[0][k],mandatory[1][k]
            l.append(max(a,n-b-capacity[1][k],int(bool(sg) and k==4)))
            u.append(min(a+capacity[0][k],n-b))
            if k==1 or (not sg and k==3):
                if 1<=n<=17:return None
                if n==18:l[k]=max(l[k],18)
                if 19<=n<84:l[k]=max(l[k],min(5,(96-n)//13))
        if any(a>b for a,b in zip(l,u)) or not sum(l)<=84<=sum(u):return None
        bounds={}
        for v in allowed:
            k=v+2; n=total[k]
            low=max(l[k],84-sum(u)+u[k])
            high=min(u[k],84-sum(l)+l[k])
            assert low<=high
            t=v*(sg or 1)
            bounds[0,t]=high-mandatory[0][k]
            bounds[1,t]=n-low-mandatory[1][k]
        return bounds
    for H in maximal:
        J=[i for i,z in enumerate(Z) if z in H and (i<5 or cap[i])]
        cur={i:cap[i] for i in J}
        dirs=[(q,z) for p,q,z in candidates if all(ip(p,g)%d==0 for g in H)]
        excluded=False
        while True:
            changed=False
            for q,z in dirs:
                assert all(z[i]%d==0 for i in J)
                if 240*q%(2*d):
                    excluded=True;break
                M=240*q//d
                if q!=d:
                    pats=[] if M>192 else [(0,[0,M//2,192-M,M//2,0])]
                else:
                    pats=[(sg,[0,120-a,3*a-48,120-3*a,a]) for sg in (-1,1) for a in range(16,41)]
                all_bounds=[b for sg,n in pats if (b:=ranges(J,cur,z,n,sg)) is not None]
                if not all_bounds:
                    excluded=True;break
                for i in J:
                    key=W[i],z[i]//d
                    v=max(b.get(key,0) for b in all_bounds)
                    if v<cur[i]:cur[i]=v;changed=True
                J=[i for i in J if i<5 or cur[i]]
            if excluded:break
            if sum(cur[i] for i in J if not W[i])<84-W[:5].count(0) or sum(cur[i] for i in J if W[i])<108-W[:5].count(1):
                excluded=True;break
            if not changed:break
        if not excluded:return False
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
