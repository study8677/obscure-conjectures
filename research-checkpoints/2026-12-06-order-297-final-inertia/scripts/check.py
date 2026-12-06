from math import comb
from pathlib import Path
import sys
p=Path(sys.argv[1])
raw=(p/"star-ledger.txt").read_text().splitlines()
assert raw[-1]=="deficit, exact dual, retained: 9 11 25"
I=[tuple(map(int,row.split()))for row in raw[:-1]]
assert len(I)==len(set(I))==25
R=[]
for a,b,c,k in I:
    assert 1<=a<=b<=11 and 0<=c<a and k==18-a-b and k in range(0,9,2)
    D=a+b-2
    th=comb(a-1,2)+comb(b-1,2)+c
    T=64-k//2
    good=[]
    for r in range(max(0,128-7*k-2*th),min(6*k,k*D,T-th)+1):
        e=T-th-r
        v,w=divmod(r,D)
        if 0<=e<=comb(k,2) and (D-w)*comb(v,2)+w*comb(v+1,2)<=2*comb(k,2)+e:
            good.append(r)
    if good:R.append((a,b,c,k))
assert len(R)==14
L={9,10,11}
assert all(a in L or b in L for a,b,c,k in R)
assert all((a,b,c)==(9,9,8) for a,b,c,k in R if a in L and b in L)
for row in R:print(*row)
spectrum=[(0,1),(3,9),(11,87),(18,200)]
assert sum(m for x,m in spectrum)==297
assert sum(x*m for x,m in spectrum)==129*16+168*15
allowed=sum(m for x,m in spectrum if 18-x>7)
needed=(129+max(L)-1)//max(L)
assert allowed==10 and needed==12 and 129>allowed*max(L)
print("Positive index required:",needed,"allowed:",allowed)
