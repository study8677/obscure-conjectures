from math import comb
from fractions import Fraction as F
from itertools import product
out=[]
for k in range(0,29,2):
    for A in range(1,33):
        B=40-k-A
        if not A<=B<=32:continue
        U,V=A-1,B-1
        e=comb(U,2)+comb(V,2)
        pool={}
        for r,s in product(range(U+1),range(V+1)):
            if r+s>26 or r<U and r>=23 or s<V and s>=23: continue
            q=r-F(r*r,A)+s-F(s*s,B)+(1-F(r,A)-F(s,B))**2/(F(1,A)+F(1,B))
            if q>3:continue
            p=(A>=25 and r==U,B>=25 and s==V)
            pool[p]=max(pool.get(p,0),r+s)
        z=-1
        for i,j,both in product(range(2),repeat=3):
            if i+j+both>k or i+both>1 or j+both>1:continue
            v={(0,0):k-i-j-both,(1,0):i,(0,1):j,(1,1):both}
            if all(not n or t in pool for t,n in v.items()):
                z=max(z,sum(n*pool[t] for t,n in v.items() if n))
        if z<0:continue
        Z=min(z,U*min(k,32-A)+V*min(k,32-B))
        D=U*max(0,32-A-k)+V*max(0,32-B-k)
        T=e+min(Z+comb(k,2),(Z+26*k)//2,26*k)
        if T>=(1052-k)//2 and D<=88-3*k:
            out.append((k,A,B))
assert [row for row in out if 6 in row[1:]]==[(28,6,6)]
assert [row for row in out if row[2]>=24]==[(12,3,25),(12,4,24),(14,1,25),(14,2,24)]
def need(k,A,B):
    e=comb(A-1,2)+comb(B-1,2)
    return max(1052-k-2*e-26*k,(1052-k)//2-e-comb(k,2))
assert need(12,3,25)==177>26+11*4
assert need(14,1,25)==152>24+13*2
assert need(12,4,24)==216>6*26+6*5
assert need(14,2,24)==175>6*22+4+8*3
assert 43-9>26 and 17-9>0
assert 19**2>261 and (44-25)**2>261 and 22**2>459
print('initial modes:',len(out))
out=[(k,A,B) for k,A,B in out if A<6 and B<24]
print('remaining modes:',len(out))
for k in sorted({r[0] for r in out}):
    print(k,[r[1:] for r in out if r[0]==k])
