from fractions import Fraction as F
from math import comb
from collections import Counter

def evaluate(row):
 n,d,h,(a,b,c),mult,H=row
 assert c-h==2 and h>d and H>36
 assert sum(mult)==n-1 and sum(m*x for m,x in zip(mult,(a,b,c)))==H*h+(n-H)*d
 assert sum(m*x*x for m,x in zip(mult,(a,b,c)))==H*h*(h+1)+(n-H)*d*(d+1)
 z=F(b*c,n)
 diag=lambda x:x*x+x-(b+c)*x+b*c-z
 D,DL=diag(h),diag(d)
 E=int(D+2*h-b-c+z)
 N=int(D+z)
 V=max(E,N)+2
 off=d+h-b-c+z
 W=max(x for x in range(d) if (x-off)**2<=D*DL)
 delta=D+off-W
 upper=c*H*(n-H)//n
 kmax=min(upper//H,int(a*D/delta)) if delta>0 else upper//H
 B=(a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))
 T0=F(h**3+3*h*h-B,2)
 print('row',row)
 print(f'cut_upper {upper}; some high k <= {kmax}; edge_cap {E}; nonedge_cap {N}; mixed_cap {W}; T0 {T0}; mixed_deficit {delta}')
 for k in range(kmax+1):
  T=T0-F((h-d)*k,2)
  if T.denominator!=1:
   print(f'  k={k}: impossible triangle parity')
   continue
  m=h-k
  assert m>16
  # For an attached mark x, common highs give m, so there is at least
  # one single low: k - (N-m) = h-N > 0.
  assert h>N and F(1,2)+F(m,8)>c-d
  cts=Counter()
  for A in range(1,(m+2)//2+1):
   B=m+2-A
   if B>V:
    cts['weight']+=1
    continue
   U=comb(A-1,2)+comb(B-1,2)+A-1
   if U<T-k*W:
    cts['high_triangle']+=1
    continue
   if (A-1)*max(0,E-k-(A-1))>a*D-k*delta:
    cts['small_side_deficit']+=1
    continue
   budget=0
   for J in (A,B):
    # If this host were to have attachments, an opposite pair would share J-2 highs.
    pure=J>N+2 or J%2==1
    ch=max(0,J-(2 if pure else 3))
    side=(J-1)*min(k,E-ch)
    if pure:
     rmax=max(r for r in range(1,min(J,d,W+1)+1)
              if F(r)-F(r*r,J+1)<=c-d)
     side=min(side,k*(rmax-1))
    budget+=side
   if U+min(budget+comb(k,2),(budget+k*W)//2,k*W)<T:
    cts['mixed_triangle']+=1
    continue
   assert B>=28 and A<=2 and c-d==3
   # If pure, the clique bound allows at most 3 selected in total or >= B-2.
   assert F(4)-F(16,B+1)>3 and F(B-3)-F((B-3)**2,B+1)>3
   # If attached, the half-integral host choice already exceeds norm 3.
   assert F(1,2)+F(B-1,8)>3
   # Uniformly, a lightly selecting low sees at most two other large-host
   # neighbors; add the A-1 other highs and k-1 other marked lows.
   gap=W-(2+A-1+k-1)
   assert gap>0
   heavies=k-int((a*D-k*delta)//gap)
   need=heavies*(B-3)
   cap=(B-1)*(E-(B-2))+2*((B-1)//2)
   assert need>cap
   print('  heavy host',k,A,B,'minimum',need,'capacity',cap)
   cts['heavy-host incidence']+=1
  assert sum(cts.values())==(m+2)//2
  print(f'  k={k}: all {(m+2)//2} ordinary modes impossible',dict(sorted(cts.items())))
 print('EXCLUDED'); return True


assert evaluate((252,45,46,(2,42,48),(4,62,185),152))
