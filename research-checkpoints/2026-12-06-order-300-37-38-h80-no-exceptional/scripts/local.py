from itertools import combinations,product
from fractions import Fraction as F

def dot(a,b):return sum(x*y for x,y in zip(a,b))

def inv(A):
 n=len(A);B=[list(map(F,r))+[F(i==j)for j in range(n)]for i,r in enumerate(A)]
 for j in range(n):
  p=next((i for i in range(j,n)if B[i][j]),None)
  if p is None:return None
  B[j],B[p]=B[p],B[j];q=B[j][j];B[j]=[x/q for x in B[j]]
  for i in range(n):
   if i!=j and (q:=B[i][j]):B[i]=[x-q*y for x,y in zip(B[i],B[j])]
 return [r[n:]for r in B]
def model(g):
 n=len(g);Q=[[F(dot(x,y),4)for y in g]for x in g];I=[]
 for j in range(n):
  J=I+[j]
  if inv([[Q[i][l]for l in J]for i in J])is not None:I=J
 J=inv([[Q[i][l]for l in I]for i in I])
 V=[]
 for p in product((0,1),repeat=len(I)):
  a=[dot(x,p)for x in J];u=dot(a,p)
  if u>3:continue
  M=[dot([Q[i][l]for l in I],a)for i in range(n)]
  if any(x not in (0,1)for x in M)or not any(M):continue
  if sum(M)%2 and u>F(5,2):continue
  V.append((tuple(map(int,M)),u))
 adj=[[int(x==1)for x in r]for r in Q]
 k=[38-sum(r)for r in adj]
 assert all(0<=x<=26 and x%2==0 for x in k)
 V=[(m,u)for m,u in V if all(dot(m,r)<=(23 if m[i]else 18)for i,r in enumerate(adj))]
 A=[[m[i]for m,u in V]for i in range(n)];B=k[:]
 for i,r in enumerate(adj):
  t=sum(r[j]*r[l]*adj[j][l]for j,l in combinations(range(n),2))
  A.append([-m[i]*dot(m,r)for m,u in V]);B.append(-(956-24*k[i]-2*t))
 for i,j in combinations(range(n),2):
  A.append([m[i]*m[j]for m,u in V]);B.append((28 if adj[i][j]else 22)-dot(adj[i],adj[j]))
 for j,(m,u) in enumerate(V):
  cap=min(1 if sum(m)>20 else 220,int(F(2)/(u-1))if u>1 else 220)
  if cap<220:A.append([int(i==j)for i in range(len(V))]);B.append(cap)
 for C in [[(i,1)]for i in range(n)]+[[(i,1),(j,s)]for i,j in combinations(range(n),2)for s in (-1,1)]:
  norm=sum(Q[i][j]*a*b for i,a in C for j,b in C)
  top=sum(s for _,s in C)**2
  high=sum(sum(a*Q[i][j]for i,a in C)**2 for j in range(n))
  y=[15*sum(s*m[i]for i,s in C)**2 for m,u in V]
  A.extend((y,[-x for x in y]))
  B.extend((int(15*(34*norm-high)+12*top),int(15*(high-10*norm)-60*top)))
 return A,B,n,len(V)
