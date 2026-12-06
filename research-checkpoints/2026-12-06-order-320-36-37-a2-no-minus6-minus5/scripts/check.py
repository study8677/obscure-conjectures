from itertools import product
from math import prod

roots=(2,32,40)
s=sum(roots)
m=sum(roots[i]*roots[j] for i,j in ((0,1),(0,2),(1,2)))
assert (s,m,prod(roots),prod(roots)//320)==(74,1424,2560,8)
d=37
edge=s*(2*d)-3*d*d-m
walk_floor=2*d-1
common_weight=walk_floor-edge-8
cmin=(common_weight+d-1)//d
assert (edge,walk_floor,common_weight,cmin)==(-55,73,120,4)
assert cmin-2-4==-2 and 0-4==-4
for x,y,k,common_min in ((36,36,16,2),(36,37,-19,3),(37,37,-55,4)):
    K=s*(x+y)-(x*x+x*y+y*y)-m
    z=x+y-1-K-8; f=x+y-37
    assert (K,(z+f-1)//f)==(k,common_min)
    assert common_min+(72-x-y)-4==-2


# Cross-check the L²/L³ expansions and the union-of-walk bound
# independently on every labeled five-vertex simple graph.
N=5
pairs=[(i,j) for i in range(N) for j in range(i)]
def mul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
count=0
for bits in product((0,1),repeat=len(pairs)):
    A=[[0]*N for _ in range(N)]
    for (i,j),b in zip(pairs,bits): A[i][j]=A[j][i]=b
    deg=list(map(sum,A))
    L=[[(deg[i] if i==j else 0)-A[i][j] for j in range(N)] for i in range(N)]
    A2=mul(A,A); A3=mul(A2,A); L2=mul(L,L); L3=mul(L2,L)
    for i,j in pairs:
        e=A[i][j]; c=A2[i][j]; x,y=deg[i],deg[j]
        common=sum(deg[k] for k in range(N) if A[i][k] and A[j][k])
        assert L2[i][j]==c-(x+y)*e
        assert L3[i][j]==-(x*x+x*y+y*y)*e+(x+y)*c+common-A3[i][j]
        if e: assert A3[i][j]>=x+y-1
    count+=1
assert count==1024
print('exact matrix expansions and walk bound: 1024 labeled five-vertex graphs')
print('three degree pairs: adjacent common-neighbor minima 2,3,4; P entries >=-2 adjacent, >=-4 nonadjacent')
print('canonical first-entry -6 and -5: impossible')
