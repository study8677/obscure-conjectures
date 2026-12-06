from fractions import Fraction as F
from itertools import combinations_with_replacement

def sq(m,t,u,p):
    return u+p-F((u-p)**2,m+t)+(1-F(t*u+m*p,m+t))**2/(8-F(m*t,m+t))

for m,t in ((4,16),(4,18),(4,20),(4,24),(5,19)):
    n=m+t
    for u in range(m):
        for f in range(t-11+1):
            if f and u<3:continue
            z=u+f
            if f or u>=4:
                assert min(z+p-F((z-p)**2,n) for p in range(t-f+1))>3
    assert min(p-F(p*p,n) for p in range(4,t+1))>3
    assert all(sq(m,t,2,p)>3 for p in range(1,t+1))
    assert int(2/(sq(m,t,2,0)-1))==2
    if m==4 and t==16:assert int(2/(sq(m,t,3,0)-1))==1
    else:assert sq(m,t,3,0)>3

for B,extra in ((11,8),(13,4)):
    k=37-B;T=(1052-k)//2;T0=(B-1)*(B-2)//2+1
    X=max((B-1)*(32-B)+58-(88-3*k),T-T0-k*(k-1)//2,2*(T-T0)-26*k)
    cap=max(f for f in range(k+1) if (F(B,B+1)*f*f-3*f)/2<=T-T0-X)
    upper=(B-1)*cap+4*(k-cap)+extra
    assert upper<X
    print(f'B={B}: f<={cap}, one-low upper {upper}, needed {X}')

proper=[];whole=[]
for ds in combinations_with_replacement((15,17,19,21,23),4):
    E=sum(ds)
    if E%3 or max(ds)>E//3:continue
    if E<=60:proper.append(ds)
    if E==72:whole.append(ds)
assert proper==[(15,)*4] and len(whole)==7
print('proper with four larger hosts:',proper)
print('whole with four larger hosts:',whole)
print('proper with five larger hosts would require (11,11,11,11,13), hence is excluded')
