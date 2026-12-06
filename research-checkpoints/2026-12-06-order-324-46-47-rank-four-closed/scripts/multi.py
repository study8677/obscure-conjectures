from itertools import product, combinations
from math import gcd
from functools import reduce
from model import bits,problem,params
from row_moments import admissible_high

T=(324,46,47,9,36,49,4,51,268,100)

def states(line,marked):
    (A,cut),S,anchors,ds,P=problem('46-47',line)
    pairs=list(combinations(marked,2))
    return product(*(bits(ds,anchors[i][0],anchors[j][0],A[i][j]) for i,j in pairs))

def multi(line,marked,chosen):
    (A,cut),S,anchors,ds,P=problem('46-47',line)
    E,e,_,_,lo,up=P
    e=e[:]
    pairs=list(combinations(marked,2))
    assert len(chosen)==len(pairs)
    Z={frozenset((i,j)):z for (i,j),z in zip(pairs,chosen)}
    iz={v:i for i,v in enumerate(marked)}
    z=lambda i,j:0 if i==j else Z[frozenset((i,j))]
    sel={S.index(anchors[i]) for i in marked}
    left=[lo[u]-int(u in sel) for u in range(len(S))]
    right=[up[u]-int(u in sel) for u in range(len(S))]
    cols=[]
    for u,s in enumerate(S):
        if not right[u]:continue
        for mask in product(*(bits(ds,anchors[i][0],s[0],s[i+1]) for i in marked)):
            cols.append((u,mask))
    for l,row in enumerate(E):e[l]-=sum(row[u] for u in sel)
    E=[[row[u] for u,_ in cols] for row in E]
    G=[];g=[]
    for u in range(len(S)):
        if not right[u]:continue
        mask=[int(v==u) for v,b in cols]
        G.append(mask);g.append(right[u])
        if left[u]:
            G.append([-v for v in mask]);g.append(-left[u])
    a,b,c,*_=params(ds);V=b*c
    for i in marked:
        D=ds[anchors[i][0]]
        E.append([m[iz[i]] for u,m in cols]);e.append(D-sum(z(i,j) for j in marked))
        for k in range(1,5):
            E.append([m[iz[i]]*S[u][k] for u,m in cols])
            e.append((D-a)*anchors[i][k]-sum(z(i,j)*anchors[j][k] for j in marked))
        known=sum(z(i,j)*anchors[j][0] for j in marked)
        possible=list(admissible_high(T,anchors[i][0]))
        for sign,k in ((1,max(possible)-known),(-1,known-min(possible))):
            G.append([sign*m[iz[i]]*S[u][0] for u,m in cols]);g.append(k)
    for i,j in pairs:
        E.append([m[iz[i]]*m[iz[j]] for u,m in cols])
        before=(A[i][j]*gcd(324,V)+V)//324+(ds[anchors[i][0]]+ds[anchors[j][0]]-b-c)*z(i,j)
        e.append(before-sum(z(i,k)*z(j,k) for k in marked))
    for rows,rhs in ((E,e),(G,g)):
        for u,row in enumerate(rows):
            d=reduce(gcd,row,abs(rhs[u]))
            if d>1:rows[u]=[v//d for v in row];rhs[u]//=d
    return E,e,G,g,[0]*len(cols),[right[u] for u,m in cols]

