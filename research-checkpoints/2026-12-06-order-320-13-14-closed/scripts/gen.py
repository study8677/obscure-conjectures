from itertools import product
from math import isqrt
from root_data import root_data,dot,matvec
from sys import argv
rank=int(argv[1])
assert rank in (6,7)
A,s,H,R=root_data(rank)
AR=[matvec(A,r) for r in R]
for k in product(*(range(1+isqrt(20*s//H[j][j])) for j in range(rank))):
    cost=dot(k,matvec(H,k))
    if not 0<cost<=20*s: continue
    subset=[i for i,r in enumerate(R) if dot(r,k)==1]
    print(cost,len(subset),*k,*([0]*(7-rank)))
    for i in subset:
        print(*(dot(R[i],AR[j]) for j in subset))
