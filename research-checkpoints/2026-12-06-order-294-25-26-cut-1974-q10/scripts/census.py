from orbits import orb
from bounds_cb import bounds,dot,E,a
from fractions import Fraction as F
from collections import Counter
from itertools import combinations
import json
E0=[v for v in E if dot(v,a)==0]
for m in (12,10,8,6):
    C=Counter();N=Counter()
    for omit,_ in orb(m):
        def add(P,mask):
            V=[a]+[p[mask>>i&1]for i,p in enumerate(P)]
            X=[v for v in E0 if all(dot(v,w)in(0,4)for w in V)]
            N[len(X)]+=1
            O=V+X;n=len(O);s=len(V)
            if n<2:raise AssertionError()
            adj=[sum(1<<j for j,y in enumerate(O)if dot(x,y)==4)for x in O]
            bad=[sum(1<<j for j,y in enumerate(O)if dot(x,y)<0)for x in O]
            def rec(yes,left):
                z=yes
                dsum=0
                while z:
                    i=(z&-z).bit_length()-1; z&=z-1
                    d=(adj[i]&yes).bit_count()
                    if d>m or d+(adj[i]&left).bit_count()<6:return
                    dsum+=d
                size=yes.bit_count()
                if size>28:return
                if not left:
                    if 2*dsum>19*size:return
                    hist=Counter((adj[i]&yes).bit_count()for i in range(n)if yes>>i&1)
                    if hist[8]>1 or hist[12]>10 or hist[6]>10 or hist[12]==0:return
                    if any((adj[i]&yes).bit_count()%2 for i in range(n)if yes>>i&1):return
                    reach=1;last=0
                    while reach!=last:
                        last=reach
                        for i in range(n):
                            if reach>>i&1:reach|=adj[i]&yes
                    if reach!=yes:return
                    C[hist[10],hist[8],hist[12],hist[6]]+=1
                    print(json.dumps([m,omit,mask,[O[i]for i in range(n)if yes>>i&1]]),flush=True)
                    return
                bit=left&-left;i=bit.bit_length()-1
                rec(yes,left^bit)
                rec(yes|bit,(left^bit)&~bad[i])
            rec((1<<s)-1,((1<<n)-1)^((1<<s)-1))
        bounds(m,omit,add)
    print('m',m,'candidates',N,'components avg above 9.5',C,flush=True)
