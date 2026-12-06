import sys
"""Marked host dense/low-degree joint triangle bound."""
from fractions import Fraction as F
from math import comb
from collections import Counter

ROWS=[(288,51,52,(2,48,54),(4,95,188),32)]
def joint(k,W,total,parts,side_other):
 # Each tuple describes dense lower and upper number of selected high neighbors (other than mark),
 # sparse upper count, and allowed dense population interval.
 best=-1
 for dense_min,dense_max,sparse_max,mn,mx in parts:
  for s in range(mn,mx+1):
   l=k-s
   R=min(total,s*dense_max+l*sparse_max+side_other,k*W)
   cap=s*max(0,W-dense_min)
   E=min(comb(k,2),comb(l,2)+(cap+min(cap,s*l))//2,(k*W-R)//2)
   # R + floor((kW-R)/2) is monotone in R, and other E caps independent of R.
   best=max(best,R+E)
 return best

def evaluate(row):
 n,d,h,(a,b,c),mult,H=row
 assert c-h==2 and h>d and H==32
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
 q=c-d
 def attached_bound(J,p):
  k=h-(J-2);m=J-2
  if k<0:return -1
  tdense=min(k,max(0,N-m))
  tsparse=J-p+1<=4*q
  return comb(m,2)-(p-1)+joint(k,W,k*W,[(2*p-2,m,J-p-1,0 if tsparse else k,tdense)],0)
 def host_options(J,k):
  bound=max(x for x in range(d+1) if (x-z)**2<=D*DL)
  allowed=[r for r in range(1,min(J,d,W+1)+1) if (r==J or r<=bound) and F(r)-F(r*r,J+1)<=q]
  parts=[]
  if allowed:
   sparse=max((r for r in allowed if 2*r<=J+1),default=0)
   dense=[r for r in allowed if 2*r>J+1]
   lim=k if dense else 0
   if dense and 2*min(dense)-J>max(DL+2*d-b-c+z,DL+z):lim=min(lim,1)
   parts.append((min(dense)-1 if dense else 0,max(dense)-1 if dense else 0,max(0,sparse-1),0 if sparse else k,lim))
  if J<=N+2 and (delta<=0 or h-int(a*D/delta)<=N):
   for p in range(1,(J-1)//2+1):
    ak=h-(J-2); TT=T0-F((h-d)*ak,2)
    if (delta>0 and ak*delta>a*D) or TT.denominator!=1 or attached_bound(J,p)<TT:continue
    sparse=max(q-1,J-p-1 if J-p+1<=4*q else 0)
    parts.append((2*p,J-1,sparse,0,min(k,max(0,N-(J-2)))))
  return parts
 attachments=[]; ordinary=[]
 for k in range(max(0,h-(H-1)),kmax+1):
  T=T0-F((h-d)*k,2)
  if T.denominator!=1:
   print(f'  k={k}: impossible triangle parity')
   continue
  m=h-k
  # Exceptional cases of rank <=7 have at most 28 high vertices in a component.
  # Type E8 is impossible by the integral-center argument.
  if m<17 and m*m//4+m>=T-k*W:
   print("exceptional excluded by census",k,m)
  # The opposite pair of an attached vertex would have these same m neighbors.
  if m<=N:
   J=m+2
   for p in range(1,J//2+1):
    if attached_bound(J,p)>=T:
     attachments.append((k,J,p))
     print("retained attachment",k,J,p)
  cts=Counter()
  for A in range(1,(m+2)//2+1):
   B=m+2-A
   if B>V:
    cts['weight']+=1
    continue
   U=comb(A-1,2)+comb(B-1,2)+A-1
   if "--bipartite" in sys.argv and (A,B) in ((6,7),(7,8)):U-=A-1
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
   opts=[host_options(J,k) for J in (A,B)]
   side_caps=[max((max(upper,sparse)*k for _,upper,sparse,_,_ in ll),default=-1) for ll in opts]
   if -1 in side_caps or any(U+joint(k,W,budget,opts[i],side_caps[1-i])<T for i in (0,1)) or U+min(budget+comb(k,2),(budget+k*W)//2,k*W)<T:
    cts['mixed_triangle']+=1
    continue
   ordinary.append((k,A,B)); cts['retained']+=1
   print('retained ordinary',k,A,B)
  assert sum(cts.values())==(m+2)//2
  print(f'  k={k}: assessed {(m+2)//2} ordinary modes',dict(sorted(cts.items())))
 assert attachments==[(34,20,9)]
 assert ordinary==[(22,1,31),(22,2,30),(24,1,29),(24,2,28),(26,1,27),(28,1,25),(30,1,23),(32,1,21),(34,1,19)]
 assert 20-2*9==2 and all(20 not in (A,B) for _,A,B in ordinary)
 sizes={B for _,A,B in ordinary}
 assert all(A<=2 for _,A,B in ordinary)
 assert 2*min(sizes)>H and max(sizes)<H
 print('Attached host forces ordinary weight 20, which has no ordinary mode.')
 print('Every high belongs to a unique large host; exact size list',sorted(sizes),'cannot sum to',H)
 print('EXCLUDED')
 return True

if __name__=='__main__':
 assert all(evaluate(row) for row in ROWS)
