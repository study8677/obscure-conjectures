#!/usr/bin/env python3
"""B: generate via the lengths of decreasing blocks ending at suffix maxima."""
from collections import Counter
from sys import argv

def children(state):
    for i,b in enumerate(state,1):
        for d in range(b):
            yield (i+d,b-d)+state[i:]
    yield (len(state)+1,)

def pref_rtl(state,k):
    cnt=0
    for b in state:
        if k>=b:
            k-=b
            cnt+=1
        else:
            return cnt+k
    return cnt

def grow(D):
    E=Counter()
    for w,c in D.items():
        for u in children(w): E[u]+=c
    return E

if __name__=='__main__':
    bound=int(argv[1]) if len(argv)>1 else 17
    D=Counter({():1});A=Counter({(0,0):1})
    for n in range(1,bound+1):
        D=grow(D)
        B=Counter()
        for w,c in D.items(): B[sum(w),w[0]]+=c
        AA=Counter()
        for (m,r),c in A.items():
            for j in range(r+1): AA[m+1,j+1]+=c
            for j in range(r+1,m+1): AA[m-j+r+1,r+1]+=c
        A=AA
        assert A==B, n
        for t in range(n):
            M=Counter();R=Counter()
            for b,c in D.items():
                m=sum(b)
                if m-b[0]>=t:
                    M[b[0]]+=c
                    R[pref_rtl(b,m-t)]+=c
            assert M==R,(n,t)
        print(f'n={n} active_compositions={len(D)} ways={sum(D.values())} all_cut_histograms_equal',flush=True)
