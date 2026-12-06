from math import isqrt
from pathlib import Path
from re import fullmatch
import sys
seen={322:0,323:0}
reported={}
for line in Path(sys.argv[1]).read_text().splitlines():
    summary=fullmatch(r'order (322|323) necessary-spectra survivors (\d+)',line)
    if summary:
        n,count=map(int,summary.groups());assert n not in reported;reported[n]=count
        continue
    row=fullmatch(r'survivor (322|323) (\d+) (\d+) integer \((\d+), (\d+), (\d+)\) \((\d+), (\d+), (\d+)\) (\d+)',line)
    assert row is not None,line
    n,l,h,a,b,c,r,s,t,H=map(int,row.groups())
    assert r==1 and (b*c)%n==0 and 0<H<n
    L=l*l+l-(b+c)*l+b*c-(b*c)//n
    U=h*h+h-(b+c)*h+b*c-(b*c)//n
    assert L>0 and U>0 and isqrt(L*U)**2!=L*U
    seen[n]+=1
    print(n,l,h,'Gram diagonals',L,U,'non-square product',L*U)
assert seen==reported=={322:7,323:0}
# An irreducible cubic must give equal multiplicities, and each
# coefficient is integral. Count candidates before any tests on its roots.
for n in seen:
    irr=0
    if (n-1)%3==0:
        r=(n-1)//3
        for l in range(1,n-1):
            for h in range(l+1,n):
                S=l+h+1;T=r*S
                if T%2 or (T-n*l)%(h-l):continue
                H=(T-n*l)//(h-l)
                if not 0<H<n:continue
                T2=(n-H)*l*(l+1)+H*h*(h+1)
                z=r*S*S-T2
                if z>0 and z%(2*r)==0:irr+=1
    assert irr==0
    print(n,'irreducible cubic trace candidates',irr)
print('orders 322 and 323 excluded')
