from fractions import Fraction as F
from itertools import product,combinations,combinations_with_replacement
from math import prod

def norms(P,i,sig):
    *_,kind,a,b=P[i]
    if kind=='cp':return sum(F(1) if x==1 else F(a+1,4) if x==2 else F(0) for x in sig)
    return sum(abs(x)-F(x*x,a+b)for x in sig)

def dualdata(key,state):
    I,T,S,sh,R=state['layout'](key)
    P=state['G']['model'].__globals__['P']
    group_range=state['G']['pair_dots'].__globals__['group_range']
    W=[n*P[i][2]for i,n in sh]
    roots={i:b for i,b,_ in [*state['learned'](key),*state['certs'].get(key,([],None))[0]]}
    V=[i for i in range(len(I))if roots.get(i,1)]
    M=sorted(i for i,b in roots.items()if b)
    N={i:[{norms(P,s,g[j])for g in S[I[i]]}for j,(s,k) in enumerate(sh)]for i in V}
    J=[j for j in range(len(sh))if all(len(N[i][j])==1 for i in V)]
    D={}
    diag={}
    deletes=state['deleted'].get(key,{})
    for i in V:
        v,z,_=T[I[i]]
        Q=[N[i][j].copy().pop() for j in J]
        diag[i]=(3-v-z[-1]**2/R,*(q-z[j]**2/W[j]for q,j in zip(Q,J,strict=True)),
                 v-sum(Q)-sum(z[j]**2/W[j]for j in range(len(sh))if j not in J))
    for i,j in combinations_with_replacement(V,2):
        t,u=T[I[i]],T[I[j]]
        s=t[1][-1]*u[1][-1]/R
        centers=tuple(t[1][k]*u[1][k]/W[k]for k in range(len(sh)))
        removed={F(a,b)for a,b,n in deletes.get(f'{i},{j}',())}
        cap=diag[i][0]*diag[j][0]
        res=set()
        for A in S[I[i]]:
            for B in S[I[j]]:
                options=[{z for z,o in group_range(n,a,b)}for (n,_),a,b in zip(sh,A,B,strict=True)]
                for z in product(*options):
                    v=sum(z)
                    for h in (0,1):
                        r=h-v-s
                        if r*r<=cap and r not in removed:
                            res.add((r,*(z[k]-centers[k]for k in J),
                                    sum(z[k]-centers[k]for k in range(len(sh))if k not in J)))
        D[i,j]=tuple(sorted(res,key=lambda x:(tuple(map(abs,x)),x)))
    return V,M,D,diag

def dualsearch(bag,D,diag,cutoff=12000):
    if len(bag)<2:return True,0
    def dom(a,b):return D[min(a,b),max(a,b)]
    if any(not dom(a,b) for a,b in combinations(bag,2)):return False,0
    if any(min(diag[a])<0 for a in bag):return False,0
    tail=list(bag);order=[]
    while tail:
        if not order:
            ix=min(range(len(tail)),key=lambda i:prod(len(dom(tail[i],tail[j]))for j in range(len(tail))if j!=i))
        else:
            ix=min(range(len(tail)),key=lambda i:prod(len(dom(tail[i],j))for j in order))
        order.append(tail.pop(ix))
    nodes=0
    dim=len(diag[order[0]])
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
            v=tuple(sum(P[i][a]*coeff[i][a]*L[j][i][a]for i in range(j))for a in range(dim))
            for x in dom(order[j],order[k]):
                q=tuple(x[a]-v[a] for a in range(dim));p=P[j]
                if any(q[a] and not p[a] for a in range(dim)):continue
                r=tuple(rem[a]-q[a]*q[a]/p[a] if p[a] else rem[a] for a in range(dim))
                if min(r)>=0 and assign(j+1,coeff+[tuple(q[a]/p[a] if p[a] else F(0)for a in range(dim))],r):return True
            return False
        return assign(0,[],diag[order[k]])
    try:return add([],[]),nodes
    except Limit:return None,nodes

