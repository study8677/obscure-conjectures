from fractions import Fraction as F
from math import comb
from itertools import product
out=[]
for k in range(0,37,2):
    for A in range(1,41):
        B=48-k-A
        if not A<=B<=40:continue
        U,V=A-1,B-1; e=comb(U,2)+comb(V,2)
        mask={}
        for r,s in product(range(U+1),range(V+1)):
            if r+s>34 or (r<U and r>=31) or (s<V and s>=31):continue
            q=r-F(r*r,A)+s-F(s*s,B)+(1-F(r,A)-F(s,B))**2/(F(1,A)+F(1,B))
            if q>3:continue
            t=(A>=33 and r==U,B>=33 and s==V)
            mask[t]=max(mask.get(t,0),r+s)
        z=-1
        for i,j,q in product(range(2),repeat=3):
            if i+j+q>k or i+q>1 or j+q>1:continue
            counts={(0,0):k-i-j-q,(1,0):i,(0,1):j,(1,1):q}
            if all(not n or t in mask for t,n in counts.items()):
                z=max(z,sum(n*mask[t] for t,n in counts.items() if n))
        if z<0:continue
        Z=min(z,U*min(k,40-A)+V*min(k,40-B))
        loss=U*max(0,40-A-k)+V*max(0,40-B-k)
        T=e+min(Z+comb(k,2),(Z+34*k)//2,34*k)
        if T>=(1636-k)//2 and loss<=112-3*k:out.append((k,A,B))
assert max(A for k,A,B in out)==6
assert [(k,A,B) for k,A,B in out if B>=32]==[(12,4,32),(14,1,33),(14,2,32)]
for b in (32,33):
    assert all(3-r+F(r*r,b+1)<0 for r in range(4,b-2))
assert 59-9>34 and 25-9>0 and 57-9>33 and 24-9>0
assert 30**2>603 and (60-33)**2>333 and 27**2>333
def need(k,A,B):return 1636-k-2*(comb(A-1,2)+comb(B-1,2))-34*k
assert need(14,1,33)==154>32+13*2
assert need(12,4,32)==280>6*34+6*5
assert need(14,2,32)==216>6*30+4+8*3
print(len(out),'modes before the high-weight pruning;',len(out)-3,'after')
print('small endpoint at most six, large endpoint at most 31')
