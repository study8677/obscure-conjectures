from fractions import Fraction as F
from math import comb
from math import ceil,floor
def fits(h,H,c,a,b,A,B):
    k=c-A-B; s0=F(A*B,A+B);gt=F(320,c)-s0
    if gt<0:return False
    off=F(b*c,320)
    ph=h*h+h-(b+c)*h+b*c-off
    pl=(h-1)**2+h-1-(b+c)*(h-1)+b*c-off
    S=max(z for z in range(321) if (z-off)**2<=ph*pl)
    Sm=max(z for z in range(321) if (z-off)**2<=ph**2)
    mixed=S+2*h-1-(b+c)
    high=Sm+2*h-(b+c)
    T=(h**3+3*h*h-(a+b+c)*(h*h+h)+(a*b+a*c+b*c)*h-a*b*c+F(a*b*c,320)-k)/2
    U=T-comb(A-1,2)-comb(B-1,2)
    J=b+c-2*h-off
    D0=(A-1)*(ph-(A-2+J))+(B-1)*(ph-(B-2+J))
    L=max(U-comb(k,2),2*U-mixed*k,D0-(a*ph-k*(ph-(S-off))))
    for sA in range((A-1)*min(k,high-A+2)+1):
      for sB in range(max(0,ceil(L-sA)),min((B-1)*min(k,high-B+2),floor(U-sA))+1):
        X=sA+sB;Y=U-X
        if Y<0 or Y>comb(k,2) or 2*Y+X>k*mixed:continue
        lin=F(sA,A)+F(sB,B); R=F(1,A)+F(1,B)
        q=(F(sA*sA,A*(A-1)) if A>1 else 0)+(F(sB*sB,B*(B-1)) if B>1 else 0)+(k-lin)**2/R
        ip=lin+(k-lin)*(R-1)/R
        if not gt:
          if ip!=k: continue
        else: q+=(k-ip)**2/gt
        if q<=3*k+2*Y:return True
    return False

ROWS=((38,72,4,32,40,5,23),(46,60,4,40,48,5,29),
      (50,84,8,40,52,7,23),(58,108,4,52,60,4,38))
for h,H,a,b,c,Amax,Bmax in ROWS:
    off=F(b*c,320)
    def p(x):return x*x+x-(b+c)*x+b*c-off
    max_pair=max(n for n in range(321) if (n-off)**2<=p(h)*p(h-1))-off
    mx=floor(a*p(h)/(p(h)-max_pair))
    T0=h**3+3*h*h-(a+b+c)*(h*h+h)+(a*b+a*c+b*c)*h-a*b*c+F(a*b*c,320)
    cand=[(A,B) for A in range(1,Amax+1) for B in range(A,Bmax+1)
          if A+B-1<=H and 0<=c-A-B<=mx and (T0-(c-A-B))%2==0]
    good=[(A,B) for A,B in cand if fits(h,H,c,a,b,A,B)]
    print(f'row {h-1}/{h}; {len(cand)} tested; {len(cand)-len(good)} excluded')
    print('  surviving necessary endpoint pairs:',good)
    if h==38:assert all(A<=3 for A,B in good)
assert 3*21>72-11 and 3*21+11>72 and 72%2==0
assert 3*25>60
assert 3*34>108-11 and 3*34+12>108
print('37/38 and 45/46: only smaller degrees one or two can occur')
print('57/58 least-root-four: any three-host forces the whole component and roster (34,36,38) or (36,36,36)')
