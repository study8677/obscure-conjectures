from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,product
from collections import Counter
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def roots():
    for i,j in combinations(range(8),2):
        for a,b in product((-2,2),repeat=2):
            v=[0]*8;v[i]=a;v[j]=b
            yield tuple(v)
    for v in product((-1,1),repeat=8):
        if sum(x<0 for x in v)%2==0:yield v
def rref(a,n):
    M=[list(map(F,r))for r in a];p=0
    for j in range(n):
        i=next((k for k in range(p,len(M))if M[k][j]),None)
        if i is None:continue
        M[i],M[p]=M[p],M[i];v=M[p][j]
        M[p]=[x/v for x in M[p]]
        for i in range(len(M)):
            if i==p or not M[i][j]:continue
            t=M[i][j]
            M[i]=[x-t*y for x,y in zip(M[i],M[p])]
        p+=1
    return p,M
W=(2,2,0,0,0,0,0,0);a=(0,0,2,2,0,0,0,0)
E=[v for v in roots()if dot(v,W)==0]
V=[v for v in E if dot(v,a)==4]
pairs=[(v,tuple(x-y for x,y in zip(a,v))) for v in V if v<tuple(x-y for x,y in zip(a,v))]
assert len(E)==126 and len(pairs)==16
full=(1<<15)-1
for skip in range(16):
    P=[p for i,p in enumerate(pairs)if i!=skip]
    U=[tuple(2*x-y for x,y in zip(p[0],a))for p in P]
    B=[W,a]
    for u in U:
        if rref(B+[u],8)[0]>len(B):B.append(u)
    assert len(B)==8
    Q=[]
    for s in product((-2,2),repeat=6):
        _,M=rref([r+(t,)for r,t in zip(B,(0,0)+s)],8)
        y=tuple(row[-1]for row in M)
        d=[dot(u,y)for u in U]
        eta=F(1,2)+dot(y,y)
        if eta<=3 and all(abs(z)==2 for z in d):
            Q.append((sum(1<<i for i,z in enumerate(d)if z<0),y,3-eta))
    mat={}
    for i,j in combinations_with_replacement(range(len(Q)),2):
        _,x,p=Q[i];_,y,q=Q[j];d=F(1,2)+dot(x,y)
        mat[i,j]=[(d-t)**2<=p*q for t in (0,1)]
    base=[sum(1<<j for j in range(15)if j!=i and dot(p[0],P[j][0])==4)for i,p in enumerate(P)]
    stat=Counter();witnesses=[]
    for mask in range(1<<15):
        nbh=[p^((full^mask)if mask>>i&1 else mask)for i,p in enumerate(base)]
        degree=[n.bit_count()for n in nbh]
        T=sum(degree)//2
        if T<64 or max(degree)>12:continue
        stat['star']+=1
        L=[]
        for i,(m,y,r)in enumerate(Q):
            v=full^(m^mask)
            t=v.bit_count()
            if t>9 or t+27<164-2*T:continue
            if any((v&n).bit_count()+1>(9 if v>>j&1 else 7) for j,n in enumerate(nbh)):continue
            L.append((i,v,t))
        if not L:continue
        stat['local']+=1
        for I in combinations_with_replacement(range(len(L)),4):
            R=sum(L[i][2]for i in I)
            if R<164-2*T:continue
            E2=[]
            for p,q in combinations(range(4),2):
                i,v,_=L[I[p]];j,w,_=L[I[q]]
                common=(v&w).bit_count()+1
                ok=[t for t in (0,1)if common<=6+t and mat[i,j][t]]
                if not ok:break
                E2.append((p,q,ok))
            else:
                for z in product(*(x[2]for x in E2)):
                    if R+sum(z)<100-T:continue
                    ds=[0]*4
                    for (p,q,_),t in zip(E2,z):ds[p]+=t;ds[q]+=t
                    if all(ds[p]+L[I[p]][2]<=9 for p in range(4)):
                        witnesses.append((mask,T,[L[i]for i in I],z))
                        break
                else:continue
                break
    E0=[r for r in E if dot(r,a)==0]
    possible=0; stats=Counter()
    for mask,T,_,_ in witnesses:
        V0=[a]+[p[mask>>i&1]for i,p in enumerate(P)]
        X=[r for r in E0 if all(dot(r,v)in(0,4)for v in V0)]
        O=V0+X; N0=len(V0)
        L=[sum(1<<j for j,r in enumerate(O)if dot(v,r)==4)for v in O]
        Bad=[sum(1<<j for j,r in enumerate(O)if dot(v,r)<0)for v in O]
        for t in range(1<<len(X)):
            bits=(t<<N0)|(1<<N0)-1
            rows=[i for i in range(len(O))if bits>>i&1]
            if any(Bad[i]&bits for i in rows):continue
            D=[(bits&L[i]).bit_count()for i in rows]
            if any(d not in (7,9,11,13,15)for d in D):continue
            if any((bits&L[i]&L[j]).bit_count()>(12 if L[i]>>j&1 else 9)for i,j in combinations(rows,2)):continue
            if any(sum((bits&L[i]&L[j]).bit_count()for j in range(len(O))if (bits&L[i])>>j&1)//2 <102-F(19,2)*(19-d)for i,d in zip(rows,D)):continue
            possible+=1;stats[len(rows),sum(19-d for d in D)]+=1
            if possible==1:print('near-regular witness',skip,mask,t,D,flush=True)
    assert possible==0
    print('E7 max 15 omit',skip,'star witnesses',len(witnesses),'no full components',flush=True)

