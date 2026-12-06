from math import comb
from fractions import Fraction as F
import sys
C=lambda x:x*(x-1)//2
for line in open(sys.argv[1]):
 k,A,B,p,q,c,ok=map(int,line.split())
 if not ok:continue
 if p+q:
  if c:
   print('attached component cannot have base triangle',k,A,B,p,q,c); continue
  assert p==0 and (B,q) in ((18,8),(16,6),(16,7))
  light=B-2*q
  assert light>=2
  assert q+light+2<=12
  # For exactly two heavy hosts the center is integral; an odd number means at least three.
  if q+light+3<=12:
   assert (B,q,light)==(16,7,2) and q+light+3==12
   print('three heavy hosts and two even light hosts impossible',k,A,B,q)
  else:print('two heavy hosts, integral center',k,A,B,q)
  continue
 assert c>0
 n=A+B-c
 assert 10<=n<=12
 m=A+B-2; U=C(A-1)+C(B-1)+c; T=300-k//2
 R=2*(T-U)-18*k
 maxloss=k*m-R
 w=2 if A==B==c+1 else 1
 for half in range(k+1):
  loss=(k-half)*(m-(B+1))+(F(w*half*(n-8),2) if half>=2 else 0)
  assert loss>maxloss,(k,A,B,c,half,loss,maxloss)
 print('projection distance forces too many missing high incidences',k,A,B,c,n)
# Attached mark k=12: 24 singles, ten balanced auxiliary signs,
# one residual line, each low edge seen by at most seven highs.
assert 20*42>7*((12**2+12**2-24*3)//2)
print('k=12 attached: triangle incidences exceed edge capacity')
# Attached mark k=14: number f of universal double lows is at most two.
for f in (0,1,2):
 N=28-2*f
 threshold=1242-180*f
 var=F(9*N*N+72*(4-2*f)**2-N*81,2)
 kept=[]
 for a in range(N+1):
  b=N-a
  for p in range(a+1):
   for q in range(b+1):
    opposite=p*(a-p)+q*(b-q)
    same=C(a)+C(b)-opposite
    cross=a*b
    E=F(4*opposite+6*same+5*cross-F(9*N*N,4),2)
    if E<0 or E.denominator!=1:continue
    E=int(E)
    for x in range(opposite+1):
     for y in range(cross//4+1):
      z=E-x-y
      if not 0<=z<=same or C(N)+24*x+8*(y+same-z)>var:continue
      weight=7*x+6*y+5*z
      if weight>=threshold:kept.append((a,p,b,q,x,y,z,weight))
 if f==0:
  assert all(r[-1]!=1242 for r in kept)
 elif f==1:
  assert not kept
 else:
  for a,p,b,q,x,y,z,weight in kept:
   assert max(a,b)==N and p*(a-p)+q*(b-q)==0 and (x,y,z,weight)==(0,0,180,900)
  assert 18*(69-16)-900>18
 print('k=14 attached, doubles',f,'remaining aggregated possibilities before final check:',len(kept))
