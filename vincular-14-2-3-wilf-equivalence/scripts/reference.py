#!/usr/bin/env python3
"""Direct pattern tests on complete permutations; no prefix-state logic."""
from collections import Counter
from itertools import permutations
from sys import argv
bound=int(argv[1]) if len(argv)>1 else 8
for n in range(1,bound+1):
    statsA=Counter();statsB=Counter()
    for w in permutations(range(n)):
        a=sum(w[j]<w[i]<w[k]<w[j+1]
              for i in range(n) for j in range(i+1,n-1) for k in range(j+2,n))
        b=sum(w[i]<w[j]<w[k]<w[i+1]
              for i in range(n-1) for j in range(i+2,n) for k in range(j+1,n))
        statsA[a]+=1;statsB[b]+=1
    print(n,statsA[0],statsB[0],sorted(statsA.items()),sorted(statsB.items()),flush=True)
