#!/usr/bin/env python3
"""Count 2-14-3 avoiders using their two-parameter maximum-insertion rule."""
from collections import Counter
from sys import argv
bound=int(argv[1]) if len(argv)>1 else 29
D=Counter({(0,0):1})
for n in range(1,bound+1):
    E=Counter()
    for (m,r),c in D.items():
        for j in range(r+1): E[m+1,j+1]+=c
        for j in range(r+1,m+1): E[m-j+r+1,r+1]+=c
    D=E
    print(n,sum(D.values()),flush=True)
