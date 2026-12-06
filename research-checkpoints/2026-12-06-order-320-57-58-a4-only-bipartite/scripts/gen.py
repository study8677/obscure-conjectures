from root_data import root_data,dot,matvec
from itertools import product
from math import isqrt
from sys import argv
q=int(argv[1])
A,s,H,R=root_data(7)
for k in product(*(range(1+isqrt(q*s//H[i][i])) for i in range(7))):
    ns=dot(k,matvec(H,k))
    if not 0<ns<=q*s or ns%s==0:continue
    T=[r for r in R if dot(k,r)==1]
    print(ns,len(T),*k)
    for r in T:print(*(dot(r,matvec(A,v)) for v in T))
