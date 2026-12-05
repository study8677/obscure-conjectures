from itertools import combinations,product
def ip(a,b):return sum(x*y for x,y in zip(a,b))
R=set()
for i,j in combinations(range(8),2):
    for u,v in product((-2,2),repeat=2):
        r=[0]*8;r[i]=u;r[j]=v;R.add(tuple(r))
for r in product((-1,1),repeat=8):
    if sum(x==-1 for x in r)%2==0:R.add(r)
assert len(R)==240
c=(2,2,0,0,0,0,0,0)
S={r for r in R if ip(c,r)==4}
assert len(S)==56
assert {r for r in R if ip(c,r)>0}==S|{c}
P=set()
for r in S:
    s=tuple(u-v for u,v in zip(c,r))
    assert s!=r and s in S and ip(r,s)==-4
    P.add(tuple(sorted((r,s))))
assert len(P)==28
assert all(48-m>2*(28-m)+4 for m in range(13,29))
print('E8 center: 28 root pairs; all sizes with minimum degree at least 12 fail the center budget.')
