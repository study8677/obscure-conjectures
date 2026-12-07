from itertools import combinations,product
from collections import Counter,defaultdict
P=(2,2,0,0,0,0,0,0)
roots=[]
for i,j in combinations(range(8),2):
 for a,b in product((-2,2),repeat=2):
  r=tuple(a if k==i else b if k==j else 0 for k in range(8))
  if sum(x*y for x,y in zip(P,r))==4:roots.append(r)
for r in product((-1,1),repeat=8):
 if r.count(-1)%2==0 and sum(x*y for x,y in zip(P,r))==4:roots.append(r)
roots=sorted(roots)
pairs=[(r,tuple(a-b for a,b in zip(P,r))) for r in roots if r<tuple(a-b for a,b in zip(P,r))]
from fractions import Fraction as F
A=[sum(1<<j for j,(v,z) in enumerate(pairs) if j!=i and sum(a*b for a,b in zip(u,v))==4) for i,(u,w) in enumerate(pairs)]
def rank(M):
 # Exact fraction calculation on eight columns.
 M=[list(map(F,x)) for x in M];k=0
 for c in range(8):
  v=next((j for j in range(k,len(M)) if M[j][c]),None)
  if v is None:continue
  M[k],M[v]=M[v],M[k]
  for j in range(k+1,len(M)):
   a=M[j][c]/M[k][c]
   M[j]=[u-a*v for u,v in zip(M[j],M[k])]
  k+=1
 return k

def dot(x,y):return sum(a*b for a,b in zip(x,y))
E8=[]
for i,j in combinations(range(8),2):
 for a,b in product((-2,2),repeat=2):
  E8.append(tuple(a if k==i else b if k==j else 0 for k in range(8)))
for r in product((-1,1),repeat=8):
 if r.count(-1)%2==0:E8.append(r)
ix={r:i for i,pair in enumerate(pairs) for r in pair}
moves=[]
for v in E8:
 if dot(v,P):continue
 if v>tuple(-a for a in v):continue
 mv=[]
 for r,t in pairs:
  q=dot(v,r);assert q%4==0
  mv.append(ix[tuple(a-q//4*b for a,b in zip(r,v))])
 moves.append(mv)
good={}
for rm in combinations(range(28),3):
 J=[i for i in range(28) if i not in rm];mask=sum(1<<i for i in J);fl=sum(((A[i]&mask).bit_count()%2)<<i for i in J)
 deg=[((A[i]^fl^(mask if (fl>>i&1) else 0))&mask&~(1<<i)).bit_count() for i in J]
 if min(deg)>=6:good[rm]=(J,fl)
assert len(good)==2016
seed=min(good);Q=[seed];seen={seed}
for a in Q:
 for m in moves:
  y=tuple(sorted(m[i] for i in a))
  if y not in seen:seen.add(y);Q.append(y)
assert len(moves)==63 and seen==set(good)
print("allowable_omissions=2016 exact_orbit=2016")
J,fl=good[seed]
V=[pairs[i][fl>>i&1] for i in J]
active=[]
for x in V:
 if rank(active+[x])>len(active):active.append(x)
 assert len(active)<=8
def inverse(A):
 n=len(A);M=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
 for c in range(n):
  j=next(j for j in range(c,n) if M[j][c]);M[c],M[j]=M[j],M[c];z=M[c][c];M[c]=[x/z for x in M[c]]
  for i in range(n):
   if i!=c:
    z=M[i][c];M[i]=[a-z*b for a,b in zip(M[i],M[c])]
 return [r[n:] for r in M]
I=inverse(active);dot=lambda x,y:sum(a*b for a,b in zip(x,y))
for M in (35,39):
 U=[]
 for bits in product((0,2),repeat=8):
  y=[dot(row,bits) for row in I];q=dot(y,y)
  if q>3:continue
  ev=[dot(r,y)/2 for r in V]
  if any(x not in (0,1) for x in ev):continue
  k=int(sum(ev));s=y[0]+y[1]
  if (1-s)**2>(F(325,M)-2)*(3-q):continue
  if k%2 and 3-q<=F(3,4):continue
  U.append((k,s,q,tuple(ev)))
 D=Counter((s,q) for k,s,q,e in U)
 assert D==Counter({(F(0),F(0)):1,(F(1,2),F(1)):8,(F(1,2),F(2)):1,
                    (F(1),F(2)):6,(F(3,2),F(2)):8,(F(2),F(2)):1})
 t=(4*M-10-72-F((M-9)*2*M,325))/(M-14)
 assert t=={35:F(262,105),39:F(334,125)}[M]
 print(f"{M=} projection_types={sorted(D.items())} middle_trace_lower={t}")
Y=[]
for bits in product((0,2),repeat=8):
    y=[dot(row,bits) for row in I]
    if dot(y,y)==1 and y[0]+y[1]==F(1,2) and all(dot(r,y) in (0,2) for r in V):
        Y.append(y)
assert len(Y)==8 and all(dot(a,b)==0 for a,b in combinations(Y,2))
edges=[frozenset(i for i,y in enumerate(Y) if dot(r,y)==2) for r in V]
assert len(set(edges))==25 and all(len(e)==2 for e in edges)
missing=[e for e in combinations(range(8),2) if frozenset(e) not in edges]
assert len(missing)==3 and len({i for e in missing for i in e})==3
print(f"orthogonal_caps={len(Y)} ordinary_missing_triangle={missing}")
