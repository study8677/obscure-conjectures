from fractions import Fraction as F
from math import comb
from ast import literal_eval
from collections import Counter

def settings(row):
 n,d,h,(a,b,c),mu,H,t0=row
 t=c-b;s=c-a;z=F(b*c,n);w=c-d
 p=4+h-2*t-z; q=w*w+d-w*t-z
 if min(p,q)<0:return
 eh=int(p-4+t+z); nh=int(p+z)
 el=int(q-2*w+t+z);nl=int(q+z)
 m1=max(k for k in range(d) if (F(k)+2+w-t-z)**2<=p*q)
 m0=max(k for k in range(d) if (F(k)-z)**2<=p*q)
 T0=F(a*b*c,n)+(s+t)*(4+h)-2*s*t-8-6*h
 delta=p-(F(m1)+2+w-t-z)
 top=F(c*H*(n-H),n)
 kmax=min(h,int(top/H),int(a*p/delta) if delta>0 else h)
 return w,z,p,q,eh,nh,el,nl,m1,m0,T0,delta,kmax
def wedge(k,D,r):
 v,w=divmod(r,D)
 return (D-w)*comb(v,2)+w*comb(v+1,2)
def modes(row):
 n,d,h,(a,b,c),mu,H,t0=row
 w,z,p,q,eh,nh,el,nl,m1,m0,T0,delta,kmax=settings(row)
 ret=Counter();L=[]
 for k in range(max(0,h-H+1),kmax+1):
  D=h-k;T=(T0-(w-2)*k)/2
  if T.denominator!=1:continue
  T=int(T)
  for A in range(1,(D+2)//2+1):
   B=D+2-A
   if B>eh+2:continue
   for j in range(A):
    th=comb(A-1,2)+comb(B-1,2)+j
    if th+m1*k<T or th>T:continue
    # High edges of the star: common-high count A-2 or B-2, plus one for a shared third base vertex.
    deficit=(A-1-j)*max(0,eh-k-(A-2))+(B-1-j)*max(0,eh-k-(B-2))
    deficit+=j*max(0,eh-k-(A-1))+j*max(0,eh-k-(B-1))
    if deficit+k*delta>a*p:
     ret['deficit']+=1;continue
    good=False
    for r in range(max(0,2*(T-th)-m1*k),min(m1*k,k*D,T-th)+1):
     e=T-th-r
     if 0<=e<=comb(k,2) and wedge(k,D,r)<=(nl-1)*comb(k,2)+(el-nl)*e:good=True;break
    if not good:
     ret['wedge']+=1;continue
    L.append((A,B,j,k))
 return L,ret
if __name__=='__main__':
 for l in open('residual-12.txt'):
  r=literal_eval(l);w,z,p,q,eh,nh,el,nl,m1,m0,T0,delta,kmax=settings(r)
  S,c=modes(r)
  print(r[1:3],r[5],(eh,nh,el,nl,m1,m0,kmax),len(S),c, sorted(set(k for a,b,c,k in S)))
