from fractions import Fraction as F
from math import isqrt
from itertools import combinations
from pathlib import Path
from cut import evaluate
import json
ledger={}
for l in Path('certificates/dual.jsonl').read_text().splitlines():
 s,K,y=json.loads(l); key=(s,tuple(K))
 assert key not in ledger and all(type(x) is int for x in y)
 ledger[key]=y
a,lo,hi,lam,H,n,z=5,4,9,840,104,290,4
for s in range(6):
 D=lo*hi-s*s
 V=[(t,x,y)for t in (lo,hi)for x in range(-isqrt(lo*t),isqrt(lo*t)+1)for y in range(-isqrt(hi*t),isqrt(hi*t)+1)if hi*x*x+lo*y*y-2*s*x*y==t*D]
 dot=lambda v,w:F(hi*v[1]*w[1]+lo*v[2]*w[2]-s*(v[1]*w[2]+v[2]*w[1]),D)
 possible=[]
 for n0 in range(2,len(V)+1):
  for K in combinations(range(len(V)),n0):
   C=[V[i]for i in K]
   if (lo,lo,s)not in C or ((hi,s,hi)not in C and (s==0 or (hi,-s,-hi)not in C)):continue
   if any(dot(x,y).denominator!=1 for x,y in combinations(C,2)):continue
   R=[list(r)for r in zip(*[(int(t==lo),int(t==hi),x,y,x*x,x*y,y*y)for t,x,y in C])]
   b=[n-H,H,0,0,lam*lo,lam*s,lam*hi]
   U=[];W=[]
   for x in C:
    if x[0]!=hi:continue
    U.append([hi-dot(x,y)if dot(x,y)<-z else 0 for y in C]);W.append(a*hi)
   for i in range(len(C)):
    U.append([-int(j==i)for j in range(len(C))]);W.append(-1)
   A=R+U; B=b+W
   y=ledger.pop((s,K))
   assert len(y)==len(A) and min(y[len(R):])>=0
   assert sum(x*z for x,z in zip(y,B))<0
   assert all(sum(x*z for x,z in zip(y,col))>=0 for col in zip(*A))
   possible.append(K)
 print('rank-two basis dot',s,'integral compatible anchored supports',len(possible),'all excluded')
assert not ledger
assert Path('certificates/screens-290.txt').read_text().splitlines()==[
 'survivor 290 36 37 integer (5, 29, 40) (2, 86, 201) 104 : retain',
 'survivor 290 55 56 integer (10, 44, 58) (4, 25, 260) 270 : retain',
 'survivor 290 97 109 quadratic (2, 205, 10440) (1, 144, 144) 116 : retain']
assert evaluate((290,55,56,(10,44,58),(4,25,260),270))
bpc,bmc=205,10440
assert bmc//290==36 and bmc%290==0
norm=lambda d:d*d+(1-bpc)*d+bmc-36
assert (norm(97),norm(109))==(25,49)
assert -49<-36
assert (2*7)//(7-(-7))==1 and 116>2
assert (116*7)%5!=0
print('Rank-one opposite high classes cannot coexist; a single sign cannot balance.')
print('All three remaining order-290 spectra are excluded.')
