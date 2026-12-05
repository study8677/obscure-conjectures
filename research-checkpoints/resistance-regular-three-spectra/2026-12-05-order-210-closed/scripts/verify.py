from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

def mixed(j,k,small):
    return 15*j+small*(k-j)+comb(k-j,2)

# An attachment host and its neighbor across an even small host.
assert min(2+F(b+c,2) for b in range(13,17,2) for c in range(11,17,2))==14
print("Half-integral coordinates forced by attachments: >=14, norm >=7/2 >3")

# Pure two-star edge with (a,b)=(2,15). Each low's minimized norm
# is q-q^2/17, q=r_b+2-r_a. Counts include the marked edge in both.
pairs=[]
for a in range(1,3):
    for b in range(1,16):
        q=b+2-a
        if F(q)-F(q*q,17)<=3:pairs.append((a,b,q))
small=[a+b-2 for a,b,q in pairs if q<=3]
large=[b-1 for a,b,q in pairs if q>=14]
assert len(small)+len(large)==len(pairs)
assert max(small)==3 and min(large)==12
jmax=(14*(19-13))//min(large)
upper=max(mixed(j,13,max(small)) for j in range(jmax+1))
assert jmax==7 and upper==138<232-comb(14,2)==141
print("Host 15: mixed triangles <=138, needs 141")

# At a marked edge to a degree-one leaf of a weight-14 host.
b=14;k=15;e=comb(13,2);T=231;need=T-e
r=[r for r in range(1,15) if F(r)-F(r*r,15)<=3]
assert r==[1,2,3,4,11,12,13,14]
maxc=13*(19-12)
assert maxc==91 and need==153
jmax=maxc//10
assert [j for j in range(jmax+1) if mixed(j,k,3)>=need and
        maxc+5*j+comb(k-j,2)>=need]==[6,7]
assert mixed(6,15,3)==need
assert 6*3-(maxc-9*3-6*10)==14>13
assert 7*5+comb(8,2)-(need-maxc)==1
assert 7*3-1-3==17>13
for r1,r2 in combinations_with_replacement(range(11,15),2):
    overlap=r1+r2-14+1
    if overlap<=min(r1,r2):
        z=F(overlap)-F(r1*r2,15)
        res1=3-r1+F(r1*r1,15)
        res2=3-r2+F(r2*r2,15)
        assert z>0 and z*z>res1*res2
print("Host 14: a degree-one small neighbor is impossible, so all its small neighbors have degree 3")

parts=[p for p in combinations_with_replacement(range(10,15),5) if sum(p)==68]
assert parts==[(12,14,14,14,14),(13,13,14,14,14)]
assert max(r for r in range(10) if F(r)-F(r*r,17)<=3)==3
assert max(mixed(j,13,4) for j in range(8))==144<232-(comb(13,2)+comb(2,2))==153
print("Host partition 13,13,14,14,14: mixed triangles <=144, needs 153")

leaves=[u for u in range(13) if (68-u)%3==0]
assert leaves==[2,5,8,11]
for u in leaves:
    w=(68-u)//3
    d=5+w+u
    assert w<28 and 12-u>0 and d>=29
    assert all(F(s)-F(s*s,d)>3 for s in range(4,13))
    assert 4*(1-F(3,d))>3
print("Host partition 12,14,14,14,14: connected base, integer support <=3, mixed triangles <=144, needs 153")
print("The five generalized-line hosts cannot be assembled.")
