from fractions import Fraction as F
from math import comb
from pathlib import Path
import re
n,d,h,a,b,c,H=304,35,36,6,28,38,172
z=F(b*c,n)
Q=lambda x:x*x+(1-b-c)*x+b*c-z
D,DL=Q(h),Q(d)
offset=d+h-b-c+z
W=max(x for x in range(d) if (x-offset)**2<=D*DL)
E=int(D+2*h-b-c+z)
upper=c*H*(n-H)//n
assert upper==2838 and upper<17*H and W==21 and E==26
data={tuple(map(int,x))for x in re.findall(r'^retained ordinary (\d+) (\d+) (\d+)$',Path('certificates/ordinary.txt').read_text(),re.M)}
low={row for row in data if row[0]<=15}
assert low=={(15,5,18),(15,6,17)}
for k,A,B in sorted(low):
    T=(837-k)//2
    TH=comb(A-1,2)+comb(B-1,2)
    capA=(A-1)*(E-(A-2))
    capB=(B-1)*(E-(B-2))
    S=A+B
    patterns=[(r,s) for r in range(A) for s in range(B)
              if r+s<=W and (B+r-s)*(S-(B+r-s))<=3*S]
    pairs={(0,0)}
    for _ in range(k):
        pairs={(a+r,b+s) for a,b in pairs for r,s in patterns if a+r<=capA and b+s<=capB}
    want=2*(T-TH)-k*W
    got=max((a+b for a,b in pairs),default=-1)
    assert got<want
    print('mode',k,A,B,'capacity',capA,capB,'reachable',len(pairs),'one-low upper',got,'required',want)
print('No possible marked high of mixed degree <=15.')
print('EXCLUDED')
