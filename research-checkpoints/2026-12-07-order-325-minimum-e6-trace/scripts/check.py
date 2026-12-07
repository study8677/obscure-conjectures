from itertools import product,combinations,permutations
from fractions import Fraction as F
from collections import Counter
from math import floor
E=tuple(e for e in product((-1,1),repeat=5) if e.count(-1)%2==0)
I={e:i for i,e in enumerate(E)}
adj=[sum(1<<j for j,v in enumerate(E) if sum(x!=y for x,y in zip(u,v))==2) for u in E]
moves=[]
for p in [(1,0,2,3,4),(1,2,3,4,0)]:
 moves.append(tuple(I[tuple(e[i] for i in p)] for e in E))
for k in range(1,5):
 moves.append(tuple(I[tuple(-x if i in (0,k) else x for i,x in enumerate(e))] for e in E))
def inverse(A):
 n=len(A);M=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
 for c in range(n):
  w=next((i for i in range(c,n) if M[i][c]),None)
  if w is None:return None
  M[c],M[w]=M[w],M[c];q=M[c][c];M[c]=[x/q for x in M[c]]
  for i in range(n):
   if i==c:continue
   q=M[i][c];M[i]=[x-q*y for x,y in zip(M[i],M[c])]
 return [row[n:] for row in M]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
expected={8:[((0,1,2,3,4,5,6,7),10,False)],9:[],
    10:[((0,1,2,4,8,15),16,False)],11:[],12:[((0,1,6,7),60,True)]}
for m in range(8,13):
 G=[]
 for rm in combinations(range(16),16-m):
  sel=[i for i in range(16) if i not in rm];mask=sum(1<<i for i in sel)
  if all((adj[i]&mask).bit_count()%2==0 and (adj[i]&mask).bit_count()>=6 for i in sel):G.append(rm)
 S=set(G); recorded=[]
 while S:
  rm=min(S);Q=[rm];done={rm}
  for u in Q:
   for w in moves:
    b=tuple(sorted(w[i] for i in u))
    assert b in G
    if b not in done:Q.append(b);done.add(b)
  S-=done
  sel=[i for i in range(16) if i not in rm]
  V=[(1,*E[i]) for i in sel]
  for B in combinations(V,6):
   J=inverse(B)
   if J is not None:break
  recorded.append((rm,len(done),J is not None))
  if J is None:continue
  Y={}
  for bits in product((0,1),repeat=6):
   p=tuple(dot(row,bits) for row in J)
   ev=[dot(row,p) for row in V]
   if any(x not in (0,1) for x in ev):continue
   c=p[0];y=tuple(2*b for b in p[1:]);s=4*c/3;q=F(3,4)*s*s+dot(y,y)
   if q<=3:Y[(s,*y)]=(q,int(sum(ev)))
  assert m==12 and len(Y)==20
  bad=[(p,q,k) for p,(q,k) in Y.items() if q<2*p[0]]
  assert bad==[((F(4,3),0,0,0,0,0),F(4,3),12)]
 assert recorded==expected[m]
 print(m,recorded)
assert 7>6  # The seven-high minimum-degree-six graph has Gram I+J of rank seven.
for M,t in [(35,F(62,45)),(39,F(578,375))]:
 C=F(325,M)-F(4,3)
 q,s=F(4,3),F(4,3)
 cap=2//(q-1+(1-s)**2/C)
 assert cap==5
 low=2*(F(4*M,3)-12)-cap*(2*s-q)
 assert (24+low-54-F((M-9)*4*M,3*325))/(M-14)==t
 print(M,cap,low,t)
