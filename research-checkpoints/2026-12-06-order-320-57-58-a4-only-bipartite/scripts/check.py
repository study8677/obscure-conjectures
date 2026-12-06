from fractions import Fraction as F
from math import comb
from itertools import product
qh,ql,shift=F(145,4),F(129,4),F(39,4)
assert F(58**2+58-112*58+3120)-shift==qh
assert F(57**2+57-112*57+3120)-shift==ql
assert F(133,4)**2 <= qh*ql < F(137,4)**2
assert F(133,4)**2<=qh*ql
assert 46-shift-3==F(133,4)
assert qh-F(133,4)==3 and int(4*qh/3)==48
assert (58-4)*qh+58*(4+shift)==2755
for j,rs,allowed in [(10,(2,8),[3,4,5,6]),(11,(2,),[4,6])]:
    a=F(j,4)+F(3,52);n=j-1
    assert [x for x in range(1,j) if any(abs(e-a+F(x,2))<=3-a for e in (0,1))]==allowed
    def k(r,x):
        return sum((-1)**i*comb(x,i)*comb(n-x,r-i) for i in range(r+1) if i<=x and r-i<=n-x)
    assert sum(k(r,0)for r in rs)==45
    assert all(sum(k(r,x)for r in rs)==-3 for x in allowed)
assert 2*(60-48)==24 and 2*(1+5)+1==13>12
print('opposite-pair host reduction: no attached component')
# attachment-free bipartite mode ledger
out=[]
for k in range(1,48,2):
    for A in range(1,53):
        B=60-k-A
        if not A<=B<=52:continue
        U,V=A-1,B-1;e=comb(U,2)+comb(V,2)
        pool={}
        for r,s in product(range(U+1),range(V+1)):
            if r+s>46 or r<U and r>=43 or s<V and s>=43:continue
            a=r-F(r*r,A)+s-F(s*s,B)+(1-F(r,A)-F(s,B))**2/(F(1,A)+F(1,B))
            if a>3:continue
            t=(A>44 and r==U,B>44 and s==V)
            pool[t]=max(pool.get(t,0),r+s)
        z=-1
        for i,j,t in product(range(2),repeat=3):
            if i+j+t>k or i+t>1 or j+t>1:continue
            counts={(0,0):k-i-j-t,(1,0):i,(0,1):j,(1,1):t}
            if all(not n or a in pool for a,n in counts.items()):
                z=max(z,sum(n*pool[a] for a,n in counts.items() if n))
        if z<0:continue
        Z=min(z,U*min(k,52-A)+V*min(k,52-B))
        D=U*max(0,52-A-k)+V*max(0,52-B-k)
        if e+min(Z+comb(k,2),(Z+46*k)//2,46*k)>=(2755-k)//2 and D<=145-3*k:
            out.append((k,A,B))
print('mode counts:',len(out),'maxima:',max(a for k,a,b in out),max(b for k,a,b in out))
for k in sorted(set(k for k,_,_ in out)):
    print(k,[(a,b) for r,a,b in out if r==k])
