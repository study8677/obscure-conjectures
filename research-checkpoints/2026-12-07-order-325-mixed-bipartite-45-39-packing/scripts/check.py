from fractions import Fraction as F
from itertools import combinations, product

def typ(a,b,edges,raw):
    v=a+b
    T=sum(raw[:a])-sum(raw[a:])
    y=tuple(F(x)-F(T if i<a else -T,v) for i,x in enumerate(raw))
    q=sum(x*x for x in y)
    s=(b*sum(y[:a])+a*sum(y[a:]))/v
    e=sum(x*x for x in y[a:])-sum(y[a:])**2/b
    k=sum(y[i]+y[j] for i,j in edges)
    return q,s,e,k

edges5=[(i,j) for i in range(5) for j in range(5,14)]
# Maximum valid mark size is four on either side by q<=3.
before={(F(0),F(0),F(0),F(0))}
for i,n in [(0,5),(5,9)]:
    for k in range(1,n+1):
        t=typ(5,9,edges5,[int(i<=j<i+k) for j in range(14)])
        if t[0]<=3:before.add(t)
assert len(before)==9
# Hub four violates residual charge against the whole common vector.
assert (1-F(18,7))**2>(F(325,39)-F(45,14))*F(1,7)
# Hub three cannot see an outside high and sees 27 inside.
assert F(33,14)>=F(9,4) and 27%2==1
# For the target leaf-four low, large leaf overlaps cannot coexist.
# Compare squared residual norm product instead of rounding roots.
for q,z in [(F(33,14),F(15,7)),(F(20,7),F(13,7))]:
    assert z>1 and (z-1)**2>(3-q)*F(1,7)
assert 70+16*10+16*15//2==350<(684+20)//2
types5={t for t in before if (t[0],t[1]) not in {
    (F(20,7),F(18,7)),(F(33,14),F(27,14)),(F(20,7),F(10,7))}}
edges3=[(i,j) for i in range(3) for j in range(3,40) if j==3 or (j-4)//12==i]
assert len(edges3)==39
types3=set()
for k in range(3):
    for J in combinations(range(40),k):
        for signs in product((-1,1),repeat=k):
            raw=[0]*40
            for j,s in zip(J,signs,strict=True): raw[j]=s
            if any(raw[i]+raw[j] not in (0,1) for i,j in edges3):
                continue
            types3.add(typ(3,37,edges3,raw))
C=F(325,39)-F(45,14)-F(111,40)
checks=[]
for q1,s1,e1,k1 in sorted(types5):
    for q2,s2,e2,k2 in sorted(types3):
        if q1+q2>3 or (k1+k2)%2 or (1-s1-s2)**2>C*(3-q1-q2):
            continue
        value=1036*s1+720*s2+333*e1+666*e2
        assert value<=1368
        checks.append(value)
assert len(checks)==14 and max(checks)==1368
S1=39*F(45,14)-45
S2=39*F(111,40)-39
E1=(9-F(45,9))*8
E2=(9-F(39,37))*36
required=1036*S1+720*S2+333*E1+666*E2
assert required-1368*241==4572
print("allowed pairs",len(checks),"required",required,"upper",1368*241,"gap",4572)
print("pair values",checks)
