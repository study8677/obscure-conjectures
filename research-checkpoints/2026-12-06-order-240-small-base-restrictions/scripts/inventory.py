from itertools import combinations_with_replacement
from math import comb
D=[(18,11,11,[10]),(20,9,11,[8]),(20,10,10,[8,9]),(22,7,11,[6]),
(22,8,10,[6,7]),(22,9,9,[6,7,8]),(24,5,11,[4]),(24,6,10,[4,5]),(24,7,9,[4,5,6]),(24,8,8,[4,5,6,7])]
for k,A,B,L in D:
    for t in L:
        e=comb(A-1,2)+comb(B-1,2)+t;T=481-k//2
        lo=max(T-e-comb(k,2),2*(T-e)-23*k)
        hi=(20-A)*(A+1)+(20-B)*(B+1)
        assert lo>hi
        print('dense integer-only mode',k,A,B,t,'lower/upper',lo,hi)
print('A dense base uses at most twelve coordinate axes.')
H=104
size4=[]
for B in (12,22,24):
    if H-4*B>=15:size4.append(B)
assert size4==[12,22]
size5=[x for x in combinations_with_replacement((12,22,24),5) if sum(x)==H]
assert size5==[(12,22,22,24,24)]
print('only 4-host weights:',size4)
print('only 5-host weights:',size5)
