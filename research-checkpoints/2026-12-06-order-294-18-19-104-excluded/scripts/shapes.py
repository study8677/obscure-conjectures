from fractions import Fraction as F
import json
from orbits import *
for m in (13,11):
 k=19-m; T=102-k//2
 for ref,size in orb(m):
    P=[p for i,p in enumerate(pairs)if not ref>>i&1]; F0=(1<<m)-1
    V=[p[0]for p in P]
    base=[sum(1<<j for j,w in enumerate(V)if dot(v,w)==4)for v in V]
    E0=[r for r in E if dot(r,a)==0]
    stat=Counter()
    for mask in range(1<<m):
        nbh=[p^((F0^mask)if mask>>i&1 else mask)for i,p in enumerate(base)]
        deg=[n.bit_count()for n in nbh]
        hT=sum(deg)//2
        if hT<T-9*k or max(deg)>12:continue
        V0=[p[mask>>i&1]for i,p in enumerate(P)]
        X=[r for r in E0 if all(dot(r,v)in(0,4)for v in V0)]
        O=[a]+V0+X; n0=m+1
        L=[sum(1<<j for j,r in enumerate(O)if dot(v,r)==4)for v in O]
        Bad=[sum(1<<j for j,r in enumerate(O)if dot(v,r)<0)for v in O]
        for t in range(1<<len(X)):
            bits=(t<<n0)|(1<<n0)-1
            rows=[i for i in range(len(O))if bits>>i&1]
            if any(Bad[i]&bits for i in rows):continue
            D=[(bits&L[i]).bit_count()for i in rows]
            if any(d not in range(7,m+1,2)for d in D):continue
            if any((bits&L[i]&L[j]).bit_count()>(12 if L[i]>>j&1 else 9)for i,j in combinations(rows,2)):continue
            if any(sum((bits&L[i]&L[j]).bit_count()for j in range(len(O))if (bits&L[i])>>j&1)//2 <102-F(19,2)*(19-d)for i,d in zip(rows,D)):continue
            stat[len(rows),sum(19-d for d in D)]+=1
            print(json.dumps([O[i]for i in rows]))
    assert all(k>=10*s for (s,k) in stat)
    print('E7 max',m,'orbit',ref,'component (size,mixed degree sum)',sorted(stat.items()),flush=True)
