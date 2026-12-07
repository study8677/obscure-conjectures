from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,permutations

R=F(7,3)
Q=lambda k:F(k)-F(k*k,14)
S=tuple(k for k in range(14) if Q(k)<=3)
T=[]
for opp,k in ((0,0),(9,1),(9,2),(5,1),(5,2)):
    for z in combinations_with_replacement(S,3):
        q=Q(k)+sum(map(Q,z))
        charges=(F(k*opp,14),F(sum(z),14))
        rem=1-sum(charges)
        if q>3 or (k*opp+sum(z))%2 or rem*rem>R*(3-q):
            continue
        e0=k-F(k*k,9) if opp==5 else 0
        e1=sum(i-F(i*i,13)for i in z)
        T.append((opp,k,z,q,charges,rem,e0,e1))
assert len(T)==13
A,B,D,E=2,1,5,11
assert T[A][:3]==(0,0,(0,0,10)) and T[B][:3]==(0,0,(0,0,2))
assert T[D][:3]==(0,0,(0,1,13)) and T[E][:3]==(5,1,(0,0,13))

def dots(a,b,n):
    return [F(j)-F(a*b,14) for j in range(max(0,a+b-n),min(a,b)+1)]

def can_edge(x,y):
    a,m,Z,q,_,c,*_=x
    b,n,W,u,_,f,*_=y
    base=([F(0)] if not m or not n else [F(m*n,14)] if a!=b
          else dots(m,n,14-a))
    center=c*f/R
    product=(3-q-c*c/R)*(3-u-f*f/R)
    assert product>=0
    for w in set(permutations(W)):
        values=set(base)
        for i,j in zip(Z,w,strict=True):
            values={e+v for e in values for v in dots(i,j,13)}
        if any((1-e-center)**2<=product for e in values):
            return True
    return False

assert {i for i,y in enumerate(T) if can_edge(T[A],y)}=={A,B,D,E}
assert T[A][3]==F(20,7) and T[A][5]==F(2,7)
assert T[B][3]==F(12,7) and T[B][5]==F(6,7)
assert T[D][3]==T[E][3]==F(13,7)
R0=R-F(4,7)
assert R0==F(37,21)
for typ in (D,E):
    c=T[typ][5]-F(4,7)
    assert F(6,7)+2*c*c/R0>1
    print('type',typ,'connector pair dot lower bound',F(6,7)+2*c*c/R0)
assert 3*(6-1)+6+1+1==23<26==36-10

weights=(-2,F(14,9),F(14,13),F(1,2),1)
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
for i,(_,_,_,_,s,_,e0,e1) in enumerate(T):
    v=dot(weights,(1,*s,e0,e1))
    if i!=A:assert v<=0
    print(i,v)
rhs=(241,39*F(45,14)-45,39*F(39,14)-39,32,288)
assert dot(weights,rhs)==22>0
print('positive separation margin',dot(weights,rhs))
