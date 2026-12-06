from itertools import product
from math import isqrt
from root_data import root_data,dot,matvec
A,s,H,R=root_data(7)
assert s==2
AR=[matvec(A,r) for r in R]
for k in product(*(range(1+isqrt(80*s//7//H[j][j])) for j in range(7))):
    cost=dot(k,matvec(H,k))
    if not 0<cost<=80*s//7: continue
    subset=[i for i,r in enumerate(R) if dot(r,k)==1]
    print(cost,len(subset),*k)
    for i in subset:
        print(*(dot(R[i],AR[j]) for j in subset))
