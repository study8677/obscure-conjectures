from fractions import Fraction as F
from pathlib import Path
import json,sys
p=Path(sys.argv[1]);J=19;n=20
assert [r for r in range(4,J+1) if r-F(r*r,n)<=3]==[17,18,19]
assert [n*(3-r+F(r*r,n))for r in (17,18,19)]==[9,24,41]
assert n*15-17**2==11>9
assert n*16-17*18==14 and n*17-17*19==17
assert 2*F(14**2,9)-24>4 and 2*F(17**2,9)-41>1
assert (F(14*17,9)-F(40,9))>2
assert -F(28,3)-F(20,3)==-16 and -F(28,3)+F(20,3)<4
assert (-18+F(14,3))**2>F(20,9)*40
assert (2+F(34,3))**2==20*F(80,9)
assert (F(6**2,9)+F(20,3)**2/F(80,9))==9
assert 5*15+20*(-5)<0
assert 3*20+6*(-20)<0
assert (12+18)**2>15*20
assert 24*(4+F(20,3))==16**2
assert 24*(1+F(40,4))<18**2
assert 41*(4+F(20,6))<18**2
assert 41*(1+F(40,6))<19**2
assert F(2*18**2,41-19)>24
assert 2*F(2*18**2,41+1)-24>4
assert F(20,7)>2+F(15,20)
# Star calculations for a full vertex with four or five nonneighbors.
def dotstar(d,A,B):
    # Leaves: 40I+J; subtract their projection from the hub.
    pair=sum(a*b for a,b in zip(A[1:],B[1:]))/F(40)-F(sum(A[1:])*sum(B[1:]),40*(40+d))
    ah=A[0]+F(19*sum(A[1:]),40+d);bh=B[0]+F(19*sum(B[1:]),40+d)
    return pair+ah*bh/(41-F(19**2*d,40+d))
for d in (4,5):
    assert F(361,41)>1+F(40,d)-F(40,d*d)
    for t in range(2,d+1):
        b=[1]+[-19]*t+[1]*(d-t)
        assert dotstar(d,b,b)>41
v=[1]*6;w=v[:];w[1]=-19;z=v[:];z[2]=-19
assert dotstar(5,v,v)==11 and dotstar(5,w,w)==41
assert dotstar(5,v,w)==-19 and dotstar(5,w,z)==31
B=[set()for _ in range(11)]
for i,j in [(0,j)for j in range(1,6)]+[(6,1)]+[(6,j)for j in range(7,11)]:
    B[i].add(j);B[j].add(i)
G=[set(range(11))-{i}-b for i,b in enumerate(B)]
c=[(8 if j in G[i] else 5)-len(G[i]&G[j])for i in range(11)for j in range(i+1,11)]
assert sum(c)==74<3*28 and min(c)==0
assert 14*16-4==220<221 and 13*16<221
A=json.loads((p/'input.json').read_text())['pure_rows'];S=[r for r in A if r[1]<19]
assert len(A)==5 and len(S)==4
out={'mixed_pairing_gap':'1','pure_rows':S}
print(json.dumps(out,sort_keys=True,indent=2))
