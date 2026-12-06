from fractions import Fraction as F
from math import comb
from collections import Counter

ROWS=[(280, 23, 26, (2, 20, 28), (5, 114, 160), 110), (280, 23, 26, (2, 20, 28), (7, 49, 223), 266), (280, 32, 33, (7, 24, 35), (6, 39, 234), 208), (280, 33, 40, (2, 30, 42), (2, 124, 153), 130), (280, 33, 40, (2, 30, 42), (3, 74, 202), 210), (280, 36, 38, (7, 28, 40), (2, 68, 209), 99), (280, 36, 38, (7, 28, 40), (4, 46, 229), 198), (280, 39, 40, (10, 28, 42), (4, 35, 240), 180), (280, 44, 46, (8, 35, 48), (4, 34, 241), 235), (280, 53, 54, (10, 42, 56), (4, 24, 251), 264), (280, 58, 68, (1, 56, 70), (2, 83, 194), 199), (280, 61, 68, (2, 58, 70), (2, 103, 174), 154), (280, 62, 68, (5, 56, 70), (2, 51, 226), 221), (280, 65, 68, (8, 56, 70), (2, 48, 229), 178), (280, 67, 68, (10, 56, 70), (3, 23, 253), 268), (280, 72, 78, (1, 70, 80), (2, 118, 159), 137)]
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
   print("exceptional unresolved",k,m); return False
  # The opposite pair of an attached vertex would have these same m neighbors.
  if m<=N:
   print("attachment unresolved",k,m,N); return False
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
    pure=J>N+2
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
   print('ordinary unresolved',k,A,B); return False
  assert sum(cts.values())==(m+2)//2
  print(f'  k={k}: all {(m+2)//2} ordinary modes impossible',dict(sorted(cts.items())))
 print('EXCLUDED'); return True

if __name__=='__main__':
 closed=[row for row in ROWS if evaluate(row)]
 print("Closed",closed)

