from itertools import product,combinations
from fractions import Fraction as F

from math import comb


def dot(x,y):return sum(a*b for a,b in zip(x,y))
def build(p,q,r):
 n=2+p+q+r
 H=[]
 for j in range(q):
  for i in range(2):
   v=[0]*n;v[i]=v[2+j]=1;H.append(v)
 for j in range(p):
  for s in (-1,1):
   v=[0]*n;v[0]=1;v[2+q+j]=s;H.append(v)
 for j in range(r):
  for t in (-1,1):
   v=[0]*n;v[1]=1;v[2+q+p+j]=t;H.append(v)
 N=len(H)
 adj=[[int(dot(x,y)==1)for y in H]for x in H]
 k=[19-sum(r)for r in adj]
 V=[]
 for t in range(4):
  for U in combinations(range(n),t):
   for S in product((-2,2),repeat=t):
    z=[0]*n
    for i,s in zip(U,S):z[i]=s
    V.append(z)
 V.extend(product((-1,1),repeat=n))
 P=[]
 for z in V:
  c=[dot(z,x)for x in H]
  if any(w not in (0,2)for w in c):continue
  m=[w//2 for w in c]
  if not any(m)or any(dot(row,m)>(9 if j else 7)for row,j in zip(adj,m)):continue
  P.append((m,z,dot(z,z)))
 A=[[m[i]for m,z,s in P]for i in range(N)];b=k[:]
 for i,row in enumerate(adj):
  T=sum(row[j]*row[l]*adj[j][l]for j,l in combinations(range(N),2))
  A.append([-m[i]*dot(row,m)for m,z,s in P])
  b.append(-(204-10*k[i]-2*T))
 for i,j in combinations(range(N),2):
  A.append([m[i]*m[j]for m,z,s in P])
  b.append((12 if adj[i][j] else 9)-dot(adj[i],adj[j]))
 for t,(m,z,s) in enumerate(P):
  if s<=4:continue
  A.append([int(i==t)for i in range(len(P))])
  b.append(min(1 if sum(m)>7 else 256,8//(s-4)))
 for w in [[int(i==j)for j in range(n)]for i in range(n)]+[[int(k==i)+s*int(k==j)for k in range(n)]for i,j in combinations(range(n),2)for s in (-1,1)]:
    hi=sum(dot(w,u)**2 for u in H)
    f=w[0]+w[1]
    low=[dot(w,z)**2 for m,z,s in P]
    for h in (-1,1):
      A.append([h*7*x for x in low])
      b.append((504*dot(w,w)+6*f*f-28*hi)if h==1 else (-196*dot(w,w)-28*f*f+28*hi))
 return A,b,N,len(P)
