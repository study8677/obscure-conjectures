from fractions import Fraction as F

def wedges(n,e):
    if not n:
        assert e==0
        return 0
    k,m=divmod(2*e,n)
    return (n-m)*k*(k-1)//2+m*(k+1)*k//2

caps=[]
for r in range(9,17):
 out=[]
 for j in range(r+1):
    n=r-j
    if (1-F(r-2*j,4))**2>(12-F(r,4))*(4-F(r,4)):
        continue
    for e in range(min(23,n*(n-1)//2)+1):
        if wedges(n,e)<=43+min(23,e+int(27*(4-F(r,4)))):out.append(j*n+e)
 caps.append(max(out))
assert caps==[33,39,45,52,59,66,74,80]
assert wedges(9,20)>43+20 and wedges(10,21)>43+21
assert all(wedges(9,e)>43+e for e in range(20,24))
assert all(wedges(10,e)>43+e for e in range(21,24))
assert 3*F(15,4)+3*F(1,4)==12 and 3*73<221
assert F(6)*(18-5)/F(18+1)>4
assert 8*18>103
print('Ordinary nonbipartite order caps at ranks 9 through 16:',caps)
print('Three rank-15 ordinary nonbipartite components cannot occur.')
print('Owner-site augmented degree <=13 for petals, ordinary star order <=17.')
