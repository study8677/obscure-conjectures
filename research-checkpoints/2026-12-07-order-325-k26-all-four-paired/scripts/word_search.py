from itertools import combinations
from functools import lru_cache
from collections import Counter
P=tuple(x for x in range(64)if x.bit_count()%2==0);Q=tuple(x for x in range(64)if x.bit_count()%2)
def mask(x):return sum(1<<v for v in x)
def near(words,dx):
    return [mask(y for y in words if (x^y).bit_count()in dx)for x in range(64)]
evens=mask(P);odds=mask(Q);H=near(Q,{3,5});L=near(Q,{1,3})
ctr=Counter()
def fit(xs,r):
    v=(1<<64)-1
    for x in xs:v&=r[x]
    return v
@lru_cache(None)
def cand(m,k):
    z=[i for i in range(64)if (m>>i)&1]
    return [a for a in combinations(z,k)if all((u^v).bit_count()>=4 for u,v in combinations(a,2))]
# Use OR (not XOR): size-two antipodal classes produce identical masks.
@lru_cache(None)
def block(a):
    return mask(a)|mask(63^v for v in a)
@lru_cache(None)
def bound(m):
    return next(k for k in range(4,-1,-1)if cand(m,k))
def odd(A,need):
    V=[]
    for i in range(4):
        m=odds
        for j,a in enumerate(A):m&=fit(a,L if i==j else H)
        V.append(m)
    ids=sorted(range(4),key=lambda i:(bound(V[i]),V[i].bit_count()))
    def go(rem,n):
        ubs=[bound(V[i]&rem)for i in ids]
        if sum(ubs)<n:return False
        if not ids:return n<=0
        i=ids.pop(0);q=V[i]&rem;mx=bound(q)
        for k in range(mx,max(0,n-sum(bound(V[j]&rem)for j in ids))-1,-1):
            for a in cand(q,k):
                yield0=go(rem&~block(a),n-k)
                if yield0 is not False:return (a,yield0)
        ids.insert(0,i);return False
    return go(odds,need)
a0=(0,15,51,60)
def even(A,avail,sz,prev):
    if len(A)==4:
        ctr[sz]+=1
        w=odd(A,28-sz)
        if w is not False:print('FOUND',A,w,flush=True);return True
        return False
    for n in range(prev,max(1,14-sz-4*(3-len(A))) -1,-1):
        for a in cand(avail,n):
            if even([*A,a],avail&~block(a),sz+n,n):return True
    return False
if __name__=='__main__':
 print(even([a0],evens&~block(a0),4,4),ctr,flush=True)
