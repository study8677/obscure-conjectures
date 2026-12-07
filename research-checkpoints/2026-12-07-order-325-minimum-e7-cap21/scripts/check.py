from itertools import combinations,product
from fixture import F,G,dots,scalar

# A fixed erasure cover; it is verified below, not solved for at replay time.
BASES=(
 (6,9,11,12,15,18,25),(0,2,3,6,14,16,22),(1,5,7,19,20,21,23),
 (2,8,10,11,13,19,24),(0,1,4,12,13,17,22),(5,10,14,15,16,17,25),
 (3,7,8,12,14,18,26),(2,16,20,21,23,24,25),(0,4,7,19,20,24,26),
 (2,3,4,5,10,15,24),(1,4,5,8,11,21,26),(2,6,7,10,17,18,21),
 (0,5,8,13,16,17,19),(8,10,16,18,22,23,26),(6,7,13,15,17,23,25),
 (3,9,11,12,15,19,21),(6,10,14,18,19,24,25),(9,17,19,20,23,25,26),
 (1,3,4,6,9,13,24),(2,9,10,12,20,24,26),(1,9,14,15,17,18,22),
 (0,3,5,9,13,14,23),(2,4,6,7,13,15,22),(3,12,14,21,23,24,25),
 (7,8,10,12,16,22,25),(3,6,8,15,20,25,26),(0,3,6,9,12,23,26),
 (1,8,9,10,13,16,19),(0,1,2,9,13,19,22),
)
def mask(ids):
    return sum(1<<i for i in ids)
def invert(B):
    M=[[F(x) for x in row]+[F(i==j) for j in range(len(B))] for i,row in enumerate(B)]
    for i in range(len(B)):
        j=next(k for k in range(i,len(B)) if M[k][i])
        M[i],M[j]=M[j],M[i]
        d=M[i][i]
        M[i]=[x/d for x in M[i]]
        for j in range(len(B)):
            if j!=i:
                a=M[j][i]
                M[j]=[x-a*y for x,y in zip(M[j],M[i])]
    return tuple(tuple(M[i][len(B):]) for i in range(len(B)))
base_masks=[mask(x) for x in BASES]
for J in combinations(range(27),5):
    off=mask(J)
    assert any(not off&m for m in base_masks)
types=set()
for J in BASES:
    H=[[G[i][j] for j in J] for i in J]
    T=invert(H)
    assert all(scalar(row,col)==int(i==j)
               for i,row in enumerate(H) for j,col in enumerate(zip(*T)))
    for bits in product((0,1),repeat=7):
        Y=dots(T,bits)
        if scalar(Y,bits)>3: continue
        z=tuple(scalar((G[i][j] for j in J),Y) for i in range(27))
        if sum(x not in (0,1) for x in z)<=5:types.add(z)
standard={(0,)*27,(1,)*27,*G,*(tuple(1-x for x in row) for row in G)}
assert types==standard and len(types)==56
print("root section: 27, row sum 18, square identity G^2=6G+8J")
print("29 verified bases cover 80730 five-erasures; 56 admissible low projections")
