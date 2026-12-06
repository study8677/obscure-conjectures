from fractions import Fraction as F
from math import comb
ROWS=((38,4,32,40,72),(46,4,40,48,60),(50,8,40,52,84),(58,4,52,60,108))
for h,a,b,c,H in ROWS:
 off=F(b*c,320)
 def p(x):return x*x+x-(b+c)*x+b*c-off
 ph,pl=p(h),p(h-1)
 S=max(j for j in range(321) if (j-off)**2<=ph*pl)
 cost=ph-(S-off);mix=S+2*h-1-(b+c)
 I=h**3+3*h*h-(a+b+c)*(h*h+h)+(a*b+a*c+b*c)*h-a*b*c+F(a*b*c,320)
 J=b+c-2*h-off
 out=[]
 for A in range(1,4):
  for B in range(A,H//A+1):
   if B<2:continue
   k=c-A-B
   if not 0<=k<=h or k*cost>a*ph or (I-k)%2:continue
   R0=F(320,c)-F(A*B,A+B)
   if R0<=0:continue
   T0=comb(A-1,2)+comb(B-1,2); T=(I-k)/2
   D0=(A-1)*(ph-(A-2+J))+(B-1)*(ph-(B-2+J))
   L=max(T-T0-comb(k,2),2*(T-T0)-k*mix,D0-(a*ph-k*cost))
   for full_side in ('A',): # assign any all-hit mask to the A-side
    def supports(m,n,full):
     for i in range(1,m+int(full)):
      sq=i-F(i*i,A+B)+(1-F(i*n,A+B))**2/R0
      if sq>3:continue
      cap=320-H if sq<=1 else min(320-H,int(2/(sq-1)))
      yield i,cap
    Ar=list(supports(A,B,full_side=='A')); Br=list(supports(B,A,full_side=='B'))
    fcap=sum(cap*comb(A-1,i-1) for i,cap in Ar)
    W=sum((i-1)*cap*comb(A-1,i-1) for i,cap in Ar)
    pmax=max([i for i,cap in Br]+[0])
    ok=False
    for f in range(min(k,fcap)+1):
     if k>f and pmax==0: continue
     if (F(B,B+1)*f*f-3*f)/2>T-T0-L:continue
     for e in range(max(0,pmax-1)*(k-f)+1):
      u=(B-1)*f+e
      base=u+(A-1)*(k-f)
      X=max(L,base)
      if X>base+min(W,(A-1)*f):continue
      q=k*k+F(u*u,B-1)-F((k+u)**2,B+1)
      if X+max(F(0),(q-3*k)/2)>T-T0:continue
      ok=True;break
     if ok:break
    if not ok:
     out.append((A,B,full_side));break
 expected={38:7,46:6,50:6,58:13}[h]
 assert len(out)==expected
 print(f'row {h-1}/{h}, roots {a},{b},{c}: {len(out)} exact exclusions')
 for A,B,side in out:print(f'  K{A},{B}')
