from fractions import Fraction as F
from itertools import chain

def parts(n,k=1):
    if n==0: yield ()
    for s in range(k,n+1):
        for tail in parts(n-s,s):yield (s,)+tail

def rank(A):
    A=[list(map(F,r)) for r in A]; ans=0
    while A:
        if any(r[i]<0 for i,r in enumerate(A)):return -1
        i=next((i for i,r in enumerate(A) if r[i]),None)
        if i is None:return ans if not any(any(r) for r in A) else -1
        p=A[i][i];pairs=[j for j in range(len(A)) if j!=i]
        A=[[A[j][k]-A[j][i]*A[i][k]/p for k in pairs] for j in pairs];ans+=1
    return ans

def paths(n,S=()):
    if len(S)>=3:
        if S<=S[::-1]:yield (S,False)
        rots=[S[i:]+S[:i] for i in range(len(S))]
        if S==min(rots+[z[::-1] for z in rots]) and abs(S[0]-S[-1])<=1 and S[1]+S[-1]<=S[0]+1 and S[-2]+S[0]<=S[-1]+1:
            yield (S,True)
    for s in range(max(1,(S[-1]-1) if S else 1),min(n,S[-1]+1 if S else n)+1):
        if len(S)>1 and S[-2]+s>S[-1]+1:continue
        yield from paths(n-s,S+(s,))

def graphs():
    for S in parts(15):
        if len(S)<=5:yield S,()
    def match(n,mn=(1,1),T=()):
        if T:
            V=tuple(chain.from_iterable(T));g=len(V)
            for U in parts(n):
                if g+len(U)-len(T)+1<=5:
                    yield V+U,tuple((i,i+1,1) for i in range(0,g,2))
        for a in range(mn[0],n//2+1):
            for b in range(max(a,mn[1] if a==mn[0] else a),min(a+1,n-a)+1):
                yield from match(n-a-b,(a,b),T+((a,b),))
    yield from match(15)
    def fill(S,E):
        for U in parts(15-sum(S)):
            yield S+U,E
    yield from fill((1,1),((0,1,2),))
    yield from fill((2,1,1,1),((0,1,1),(0,2,1),(0,3,1)))
    for S,cycle in paths(15):
        g=len(S);E=tuple((i,i+1,1) for i in range(g-1))
        if cycle:E+=((0,g-1,1),)
        yield from fill(S,E)

def matrix(S,E):
    g=len(S); A=[[27+(i==j) for j in range(g)] for i in range(g)]
    for i,j,w in E:A[i][j]-=w;A[j][i]-=w
    return A

def roster():
    for S,E in graphs():
        A=matrix(S,E)
        if 0<=rank(A)<=5:yield S,E

if __name__=='__main__':
    from collections import Counter
    R=list(roster())
    print(len(R),Counter((len(S),bool(E)) for S,E in R))
    for S,E in R:print(S,E)
