"""Exact local-mode and cut-capacity checks for the three named order-224 rows."""
from fractions import Fraction as F
from math import comb
from collections import Counter

ROWS=[
 (224,33,34,(4,28,36),(5,34,184),204),
 (224,37,38,(8,28,40),(4,27,192),180),
 (224,39,40,(6,32,42),(4,31,188),176),
]

def evaluate(row):
 n,d,h,(a,b,c),mult,H=row
 assert c-h==2 and h-d==1 and H>36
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
 kmax=upper//H
 B=(a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))
 T0=F(h**3+3*h*h-B,2)
 print('row',row)
 print(f'cut_upper {upper}; some high k <= {kmax}; edge_cap {E}; nonedge_cap {N}; mixed_cap {W}; T0 {T0}; mixed_deficit {delta}')
 for k in range(kmax+1):
  T=T0-F(k,2)
  if T.denominator!=1:
   print(f'  k={k}: impossible triangle parity')
   continue
  m=h-k
  # Exceptional cases of rank <=7 have at most 28 high vertices in a component.
  # Type E8 is impossible by the integral-center argument.
  assert m>=28
  # The opposite pair of an attached vertex would have these same m neighbors.
  assert m>N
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
    budget+=(J-1)*min(k,E-ch)
   if U+min(budget+comb(k,2),(budget+k*W)//2,k*W)<T:
    cts['mixed_triangle']+=1
    continue
   raise AssertionError(('unresolved local mode',row,k,A,B))
  assert sum(cts.values())==(m+2)//2
  print(f'  k={k}: all {(m+2)//2} ordinary modes impossible',dict(sorted(cts.items())))
 print('EXCLUDED')

if __name__=='__main__':
 for row in ROWS: evaluate(row)

def evaluate_156():
 n,d,h,a,b,c,H=224,25,26,4,20,28,156
 mult=(6,43,174)
 assert sum(mult)==n-1 and sum(m*x for m,x in zip(mult,(a,b,c)))==H*h+(n-H)*d
 assert sum(m*x*x for m,x in zip(mult,(a,b,c)))==H*h*(h+1)+(n-H)*d*(d+1)
 z=F(b*c,n)
 D=lambda s:s*s+s-(b+c)*s+b*c-z
 E=int(D(h)+2*h-b-c+z);N=int(D(h)+z)
 off=d+h-b-c+z
 W=max(x for x in range(d) if (x-off)**2<=D(d)*D(h))
 delta=D(h)+off-W
 T0=(F(h**3+3*h*h-(a+b+c)*(h*h+h)+(a*b+a*c+b*c)*h)-a*b*c*(1-F(1,n)))/2
 cut=c*H*(n-H)//n
 assert (E,N,W,delta,T0,cut)==(18,14,14,3,211,1326)
 kmax=int(a*D(h)//delta)
 assert kmax==15 and T0.denominator==1
 print('row',(n,d,h,(a,b,c),(6,43,174),H))
 print('cut_upper',cut,'edge_cap',E,'nonedge_cap',N,'mixed_cap',W,'T0',T0,'k_upper_even',kmax-(kmax%2))
 surv=[]
 for k in range(0,9,2):
  m=h-k;T=T0-F(k,2)
  assert m>16 and m>N
  local=[]
  for A in range(1,(m+2)//2+1):
   B=m+2-A
   if B>max(E,N)+2:continue
   tbase=comb(A-1,2)+comb(B-1,2)
   if tbase+A-1<T-k*W:continue
   if (A-1)*max(0,E-k-(A-1))>a*D(h)-k*delta:continue
   if B>N+2:
    # All big-side neighbors are ordinary. A crossing triangle reduces
    # their combined allowance of common lows by one, canceling its contribution.
    U=tbase+(B-1)*(E-(B-2))+(A-1)*k+comb(k,2)
    if U<T:continue
   local.append((A,B));surv.append((k,A,B))
  print(' k',k,'remaining ordinary pairs',local)
 assert surv==[(8,3,17),(8,4,16)]
 good=H-(cut-8*H)//2
 max_big=1+6 # multiplicity above c-b of cI-L
 min_big=(good+16)//17
 assert good==117 and min_big==max_big==7
 outside=H-17*max_big
 assert outside==37 and 8*H+4*outside>cut
 print('good_lower',good,'forced_big_hosts',max_big,'outside_lower',outside,
       'cut_lower',8*H+4*outside,'> cut_upper',cut)
 print('EXCLUDED')

if __name__=='__main__':
 evaluate_156()
