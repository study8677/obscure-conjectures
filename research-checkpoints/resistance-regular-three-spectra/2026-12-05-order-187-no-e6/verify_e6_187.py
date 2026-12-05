"""Exact constants for the E6 exclusion and E7 reduction."""
from itertools import product,combinations
from fractions import Fraction
from collections import Counter
from e67_centers_187 import gram,roots
from sympy import Rational,Matrix,ilcm
for n,arms,max_size,allowed in [
 (6,(2,2,1),27,{2:[2,4],5:[3]}),
 (7,(2,3,1),31,{5:[3],2:[4]})]:
 G=gram(arms);R=roots(G);A=G.inv();assert len(R)=={6:72,7:126}[n]
 found={}
 for q in product(range(3),repeat=n):
  if not any(q):continue
  Q=Matrix(q)
  t=(Q.T*A*Q)[0]
  if t<=Rational(max_size+10,16):found[q]=t
 if n==6:assert {next(i for i,x in enumerate(q) if x):v for q,v in found.items()}=={2:Rational(4,3),4:Rational(4,3),5:2}
 else:assert {next(i for i,x in enumerate(q) if x):v for q,v in found.items()}=={5:Rational(3,2),2:2}
 assert all(sum(q)==1 for q in found)
 for q,t in found.items():
  j=q.index(1);V=[r for r in R if r[j]==1]
  U=Matrix(V);M=U*G*U.T
  if (n,j) in [(6,5),(7,2)]:
   assert len(V)==({6:20,7:32}[n])
   assert all(sum(1 for k in range(len(V)) if M[i,k]==-1)==1 for i in range(len(V)))
   continue
  if n==7:
   assert len(V)==27 and all(sum(M[i,k]==1 for k in range(27))==16 for i in range(27))
   continue
  assert len(V)==16
  assert M.charpoly().as_expr().factor().equals(M.charpoly().gen**10*(M.charpoly().gen-12)*(M.charpoly().gen-4)**5)
  assert all(sum(M[i,k]==1 for k in range(16))==10 for i in range(16))
  S=ilcm(*[x.q for x in A]);B=[[int(S*x) for x in A.row(i)] for i in range(6)]
  L=[]
  for a in product(range(-2,3),repeat=6):
   z=[sum(b*u for b,u in zip(row,a)) for row in B]
   norm=sum(x*y for x,y in zip(z,a))
   if norm==0 or norm>3*S:continue
   dots=[sum(x*y for x,y in zip(a,r)) for r in V]
   if any(x not in (0,1) for x in dots) or sum(dots)>14:continue
   assert (norm,z[j],sum(dots))==(4,2,8)
   L.append((a,z))
  assert len(L)==10
  D=[[Fraction(sum(x*y for x,y in zip(a,z)),S)-Fraction(1,3) for b,z in L] for a,_ in L]
  assert all(D[i][i]==1 and Counter(row)=={1:1,-1:1,0:8} for i,row in enumerate(D))
print('PASS: both E6 slices; E7 root and minuscule centers.')
