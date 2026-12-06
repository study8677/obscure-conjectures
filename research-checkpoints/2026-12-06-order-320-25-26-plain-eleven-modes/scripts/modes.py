from math import comb,isqrt
from fractions import Fraction as F
from itertools import product

n,d,h,b,c=320,25,26,20,28
shift=F(b*c,n)
norm=lambda x:F(x*x+x-(b+c)*x+b*c)-shift
def cap(x,y,edge):
    const=shift+(x+y-b-c)*edge
    return max(t for t in range(n) if t<=const or (t-const)**2<=norm(x)*norm(y))
assert (cap(h,h,1),cap(h,d,1),cap(h,d,0),cap(d,d,1))==(18,14,11,12)
assert (h-4)*norm(h)+h*(2*h-b-c+shift)==419
assert 4*norm(h)==49 and norm(h)-(14-(h+d-b-c+shift))==3
modes=[]
for k in range(1,16,2):
    for A in range(1,21):
        B=28-k-A
        if not A<=B<=20: continue
        U,V=A-1,B-1
        e=comb(U,2)+comb(V,2)
        mask={}
        for r,s in product(range(U+1),range(V+1)):
            if r+s>14 or (r<U and r>=11) or (s<V and s>=11): continue
            budget=r-F(r*r,A)+s-F(s*s,B)+(1-F(r,A)-F(s,B))**2/(F(1,A)+F(1,B))
            if budget>3:continue
            t=(int(A>=13 and r==U),int(B>=13 and s==V))
            mask[t]=max(mask.get(t,0),r+s)
        z=-1
        for i,j,q in product(range(2),repeat=3):
            if i+j+q>k or i+q>1 or j+q>1:continue
            counts={(0,0):k-i-j-q,(1,0):i,(0,1):j,(1,1):q}
            if all(not n or t in mask for t,n in counts.items()):
                z=max(z,sum(n*mask[t] for t,n in counts.items() if n))
        if z<0:continue
        Z=min(z,U*min(k,20-A)+V*min(k,20-B))
        D=U*max(0,20-A-k)+V*max(0,20-B-k)
        T=e+min(Z+comb(k,2),(Z+14*k)//2,14*k)
        if T>=(419-k)//2 and D<=49-3*k:
            modes.append((k,A,B))
            print(k,A,B,'one-low upper',Z,'triangles upper',T,'deficit lower',D)
assert modes==[(11,5,12),(13,1,14),(13,2,13),(13,3,12),(13,4,11),(13,5,10),
               (15,1,12),(15,2,11),(15,3,10),(15,4,9),(15,5,8)]
