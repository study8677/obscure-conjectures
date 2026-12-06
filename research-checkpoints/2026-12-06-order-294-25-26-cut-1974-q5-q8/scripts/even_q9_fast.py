from itertools import combinations, combinations_with_replacement
from collections import Counter
import json

def internal(degrees):
    deg=list(degrees)
    S=[]
    def rec(i):
        while i<len(deg) and deg[i]==0:i+=1
        if i==len(deg):
            yield tuple(S);return
        for Z in combinations([j for j in range(i+1,len(deg)) if deg[j]],deg[i]):
            for j in Z:deg[j]-=1;S.append((i,j))
            if max(deg[i+1:],default=0)<=len(deg)-i-2 or i+1==len(deg):
                yield from rec(i+1)
            for j in Z:deg[j]+=1;S.pop()
    yield from rec(0)

C=Counter()
for na in range(8,12):
    for nb in range(1,13-na):
        masks=[sum(1<<i for i in V) for V in combinations(range(na),8)]
        for stars in combinations_with_replacement(masks,nb):
            c=[sum(S>>i&1 for S in stars) for i in range(na)]
            for d in range(2,na+1):
                if any(x!=2 for x in c[d:]):continue
                target=[4-x for x in c[:d]]
                t=sum(target)
                if min(target)<0 or max(target)>=d or t%2 or not 2<=t<=18:continue
                for I in internal(target):
                    adj=[set() for i in range(na+nb)]
                    for i,j in I:adj[i].add(j);adj[j].add(i)
                    for j,S in enumerate(stars,na):
                        for i in range(na):
                            if S>>i&1:adj[i].add(j);adj[j].add(i)
                    if not all(len(adj[i]&adj[j]) in (2,3) for i,j in I):continue
                    seen={0};todo=[0]
                    for i in todo:
                        for j in adj[i]-seen:seen.add(j);todo.append(j)
                    if len(seen)<na+nb:continue
                    C[na,nb,t//2]+=1
                    print(json.dumps([na,nb,t//2,I,stars],separators=(',',':')))
print(C)
