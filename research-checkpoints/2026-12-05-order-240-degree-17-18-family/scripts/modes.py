from fractions import Fraction as F
from math import comb
# n=240, degrees17/18, roots4,12,20:
# high edge cap 10, nonedge cap 6, mixed cap 6, k even ≤6.
n,d,h,a,b,c=240,17,18,4,12,20
z=F(b*c,n)
norm=lambda x:x*x+(1-b-c)*x+b*c-z
assert (norm(d),norm(h),z)==(1,5,1)
E=int(norm(h)+2*h-b-c+z)
N=int(norm(h)+z)
W=max(w for w in range(d) if (w-(d+h-b-c+z))**2<=norm(d)*norm(h))
delta=norm(h)+d+h-b-c+z-W
T0=F(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))),2)
assert (E,N,W,delta,T0)==(10,6,6,3,80)
K=int(a*norm(h)/delta)
assert K==6 and h-K>N
modes=set()
for k in (0,2,4,6):
 T=80-k//2
 m=18-k
 for A in range(1,(m+2)//2+1):
  B=m+2-A
  if B>12:continue
  z=comb(A-1,2)+comb(B-1,2)
  if z+A-1+k*6<T:continue
  modes.add((k,A,B))
print('entry modes',sorted(modes))
while True:
 degree={}
 for k,A,B in modes:
  degree.setdefault(A,set()).add(B)
  degree.setdefault(B,set()).add(A)
 left=set()
 for k,A,B in modes:
  T=80-k//2
  U,V=A-1,B-1
  connected=bool(degree[A]&degree[B])
  high=comb(U,2)+comb(V,2)+(U if connected else 0)
  if high+6*k<T:continue
  if U*max(0,10-k-U)>20-3*k:continue
  UB=U*min(k,10-(A-2))+V*min(k,10-(B-2))
  if not connected and k:
   M=0
   for r in range(U+1):
    for s in range(V+1):
     if r+s<=6 and r-F(r*r,A)+s-F(s*s,B)+(1-F(r,A)-F(s,B))**2/(F(1,A)+F(1,B))<=3:
      M=max(M,r+s)
   UB=min(UB,k*M)
  if high+min(UB+comb(k,2),(UB+6*k)//2,6*k)<T:continue
  left.add((k,A,B))
 if left==modes:break
 print('eliminated',sorted(modes-left))
 modes=left
print('exit modes',sorted(modes))

assert modes=={(0,10,10)}
