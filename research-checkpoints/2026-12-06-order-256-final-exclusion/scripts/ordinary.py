from fractions import Fraction as F
from math import comb
from collections import Counter

modes=[]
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
  # Exceptional cases of rank <=7 have at most 28 high vertices in a component.
  # Type E8 is impossible by the integral-center argument.
  if m<17 and m*m//4+m>=T-k*W:
   assert (k,m)==(14,16);print("exceptional case uses root ledger",k,m)
  # The opposite pair of an attached vertex would have these same m neighbors.
  if m<=N:
   assert k in (12,14);print("attachment case uses parity ledger",k,m)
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
    pure=J>N+2 or J%2==1 or J>22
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
   modes.append((k,A,B)); cts['two-host refinement']+=1
  assert sum(cts.values())==(m+2)//2
  print(f'  k={k}: all {(m+2)//2} ordinary modes impossible',dict(sorted(cts.items())))
 print('Local modes for refinement',modes); return True


assert evaluate((256,29,30,(4,24,32),(6,54,195),136))
assert modes==[(8, 3, 21), (8, 4, 20), (10, 1, 21), (10, 2, 20), (10, 3, 19), (10, 4, 18), (12, 1, 19), (12, 2, 18), (12, 3, 17), (12, 4, 16), (12, 5, 15), (12, 7, 13), (12, 8, 12), (12, 9, 11), (12, 10, 10), (14, 1, 17), (14, 2, 16), (14, 3, 15), (14, 4, 14), (14, 5, 13), (14, 6, 12), (14, 7, 11), (14, 8, 10), (14, 9, 9)]
