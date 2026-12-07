from itertools import product
from fractions import Fraction as F
def invert(B):
    M=[[F(x) for x in row]+[F(i==j) for j in range(len(B))] for i,row in enumerate(B)]
    for i in range(len(B)):
        t=next((k for k in range(i,len(B)) if M[k][i]),None)
        if t is None:return None
        M[t],M[i]=M[i],M[t]
        d=M[i][i]
        M[i]=[x/d for x in M[i]]
        for j in range(len(B)):
            if j!=i:
                a=M[j][i]
                M[j]=[x-a*y for x,y in zip(M[j],M[i])]
    return tuple(tuple(M[i][len(B):]) for i in range(len(B)))


R=[
(0,3,5,6,9,10,12,15,17,18,20,23,33,34,68,71),
(0,3,5,6,9,10,12,15,17,18,20,24,33,34,68,72),
(0,3,5,6,9,10,12,15,17,18,29,30,36,39,68,71),
(0,3,5,6,9,10,17,18,33,34,68,71,72,75,80,83),
]
def swap(x,i):
    return x^((3<<i) if ((x>>i)&1)!=((x>>(i+1))&1) else 0)

def gram(x,y):
    return F(4-(x^y).bit_count(),2)

covered=set()
for J,n in zip(R,(5040,10080,5040,3360),strict=True):
    assert len(J)==16 and len(set(J))==16 and 0 in J
    assert all(x.bit_count()%2==0 for x in J)
    assert all(gram(x,y)>=0 for x in J for y in J)
    assert all((d:=sum(gram(x,y)==1 for y in J))>=6 and not d%2 for x in J)
    P=[]; inv=None
    for x in J:
        U=P+[x]
        z=invert([[gram(i,j) for j in U] for i in U])
        if z is None:continue
        P=U
        inv=z
        if len(P)==8:break
    assert len(P)==8 and inv is not None
    orbit={J}
    todo=[J]
    for S in todo:
        M=[tuple(sorted(swap(x,i) for x in S)) for i in range(6)]
        M.extend(tuple(sorted(x^a for x in S)) for a in S)
        for W in M:
            if W not in orbit:
                orbit.add(W)
                todo.append(W)
    assert len(orbit)==n and not covered&orbit
    covered|=orbit

    exceptional=0
    allowed_count=0
    for bits in product((0,1),repeat=8):
        a=[sum(x*v for x,v in zip(row,bits,strict=True)) for row in inv]
        q=sum(x*v for x,v in zip(bits,a,strict=True))
        s=sum(a)
        if q>3 or (1-s)**2>F(13,3)*(3-q):
            continue
        Z=[sum(gram(x,i)*v for i,v in zip(P,a,strict=True)) for x in J]
        if any(x not in (0,1) for x in Z):
            continue
        if sum(Z)%2 and q>=F(9,4):
            continue
        allowed_count+=1
        if q>=2*s:
            continue
        assert q==2 and s==2
        exceptional+=1
    assert exceptional==14
    print(n,allowed_count,exceptional)
assert len(covered)==23520
assert F(2*140-2*14)==252
assert (32+252-72-F(72,5))/25==F(988,125)>6
print('middle trace',F(988,125))
