import sys
from fractions import Fraction as F
k=sys.argv[1]
data=list(map(int,open(sys.argv[2]).read().split()))
assert data[0]==0
case={'273-16-18-1-240':(273,16,18,1,13,21,240,2),'273-34-36-4-210':(273,34,36,4,28,39,210,8)}
n,d,h,a,b,c,H,D=case[k]
assert data[1:5]==[D,-D//2,-D//2,D]
det,t,L,R=data[5:9]
assert (det,t,L,R)==(3*D*D//4,0,1,4)
assert data[9:11]==[0,0]
# Inner-product coordinates at the two high marks.
targets={(D,-D//2),(-D//2,D),(D//2,D//2),(-D,D//2),(D//2,-D),(-D//2,-D//2)}
raw=data[11:]+data[1:5]
assert len(raw)==12 and {tuple(raw[i:i+2]) for i in range(0,12,2)}==targets
offset=F(b*c,n)
assert offset==a==D//2 and H%3==0
opposite_cap=(a*D)//(2*D)
assert 2*opposite_cap < H//3
cross_cap=(a*D)//(D+D//2)
assert 1+h-a-cross_cap>cross_cap
min_active=n-H-d+1
assert 3*min_active>n-H
print(k,'opposite cap',opposite_cap,'cross cap',cross_cap,'minimum active lows per class',min_active)
