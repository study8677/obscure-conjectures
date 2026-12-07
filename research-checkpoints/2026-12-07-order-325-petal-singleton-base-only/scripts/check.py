from math import comb
from itertools import combinations, product
def K(d,j):
    return sum((-1)**i*comb(d,i)*comb(8-d,j-i)
               for i in range(j+1) if i<=d and j-i<=8-d)
def chars(d,j):
    return sum((-1)**sum(i<d for i in J) for J in combinations(range(8),j))
for d,j in product(range(9),(1,2,3,7,8)):
    assert K(d,j)==chars(d,j)
def triple_kernel(d,s3):
    return 3*(4*K(d,2)+K(d,3)+K(d,8))+s3*(12*K(d,1)+3*K(d,2)+3*K(d,7)+12*K(d,8))
pairs=[(d,g,4*g-9+2*d) for d,g in product(range(9),(0,1))
       if abs(4*g-9+2*d)<=3]
assert pairs==[(1,1,-3),(2,1,-1),(3,0,-3),(3,1,1),(4,0,-1),(4,1,3),(5,0,1),(6,0,3)]
assert triple_kernel(0,3)==1155
assert all(triple_kernel(d,s3)==-45 for d,g,s3 in pairs)
assert 1+1155//45==26<9*4-8
cases=[(a,b,k,8*a,a*(b//2)*2+2*k)
       for a,b,k in product(range(2,9),range(2,9),range(1,9))
       if k>=a and a+b+k<=8]
assert cases==[(2,2,2,16,8),(2,2,3,16,10),(2,2,4,16,12),
               (2,3,2,16,8),(2,3,3,16,10),(2,4,2,16,12),(3,2,3,24,12)]
assert all(lo>hi for a,b,k,lo,hi in cases)
assert [k for k in range(1,9) if 2*k-2>=6 and k+1<=8]==[4,5,6,7]
print("Gram character",1155,[triple_kernel(d,s3) for d,g,s3 in pairs])
print("base profiles",cases)
print("singleton petal counts",list(range(4,8)))
