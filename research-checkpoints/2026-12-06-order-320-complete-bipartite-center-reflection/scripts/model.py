from fractions import Fraction as F
from math import comb

def case(h,a,b,c,H,A,B):
 off=F(b*c,320)
 def p(d):return d*d+d-(b+c)*d+b*c-off
 p0,p1=p(h),p(h-1)
 S=max(j for j in range(321) if (j-off)**2<=p0*p1)
 mixed=S+2*h-1-(b+c)
 k=c-A-B;T0=comb(A-1,2)+comb(B-1,2)
 T=(h**3+3*h*h - (a+b+c)*(h*h+h)+(a*b+a*c+b*c)*h-a*b*c+F(a*b*c,320)-k)/2
 cost=p0-(S-off)
 if not 0<=k or k*cost>a*p0 or T.denominator!=1:return None
 J=b+c-2*h-off
 D0=(A-1)*(p0-(A-2+J))+(B-1)*(p0-(B-2+J))
 L=max(T-T0-comb(k,2),2*(T-T0)-k*mixed,D0-(a*p0-k*cost))
 C=F(320,c);C1=F(A*B,A+B);R0=C-C1
 if R0<=0:return None
 M=[]
 for m,n,f in ((A,B,True),(B,A,False)):
  for i in range(1,m+int(f)):
   b0=F(i*n,A+B)
   q=i-F(i*i,A+B)+(1-b0)**2/R0
   if q>3:continue
   cap=320-H if q<=1 else min(320-H,int(2/(q-1)))
   if i*n>min(h-1,(p1+off)+(2*(h-1)-(b+c))):cap=min(cap,1)
   M.append((m,n,i,b0,cap*comb(m,i)))
 G=[];rhs=[];names=[]
 def cap(fn,r,name):
  G.append([fn(*z) for z in M]);rhs.append(r);names.append(name)
 cap(lambda m,n,i,*z:-i*n*(n+i-2), -A*B*L,'tri')
 for m0,n0 in ((A,B),(B,A)):
  if m0<2:continue
  get=lambda m,n,i,*z:F(i*(m-i),m*(m-1)) if (m,n)==(m0,n0) else 0
  cap(get,c-a-n0,'conmax'+str(m0))
  cap(lambda *x:-get(*x),n0-(c-b),'conmin'+str(m0))
 cap(lambda m,n,i,z0,_: (1-2*z0)**2-1,(c-a)*C+F(a)*(C-2*C1)**2/C-320,'reflect')
 E=[[i*n for m,n,i,*z in M]];e=[A*B*k]
 if not M:return None
 return M,E,e,G,rhs,names
