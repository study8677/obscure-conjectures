import itertools
from fractions import Fraction as F
from collections import Counter
from math import comb
FH=open('/tmp/resreg-next-204/order208-exceptional-components.in')
D={}
while h:=FH.readline():
 r,sc,n=map(int,h.split())
 H=[list(map(int,FH.readline().split())) for _ in range(r)]
 V=[tuple(map(int,FH.readline().split())) for _ in range(n)]
 D[r]=(sc,H,V,[])
FH=open('/tmp/profiles216.out')
while h:=FH.readline():
 r,n=map(int,h.split())
 for _ in range(n):
  w=list(map(int,FH.readline().split()))
  D[r][3].append((w[0],tuple(w[1:])))
def exact_pop(A,C,k,rows):
 n=len(rows); N=len(C)
 if not n:return 'EMPTY',0
 M=[[F(row[2][i]) for row in rows]+[F(k[i])] for i in range(N)]
 piv=[];j=0
 for c in range(n):
  r=next((l for l in range(j,N) if M[l][c]),None)
  if r is None:continue
  M[j],M[r]=M[r],M[j]
  d=M[j][c];M[j]=[x/d for x in M[j]]
  for l in range(N):
   if l!=j and (x:=M[l][c]):M[l]=[a-x*b for a,b in zip(M[l],M[j])]
  piv.append(c);j+=1
 if any(not any(row[:-1]) and row[-1] for row in M):return 'INCONSISTENT',0
 free=[i for i in range(n) if i not in piv]
 lim=[min(m,min(k[i] for i,x in enumerate(v) if x),1 if sum(v)>6 else 216) for m,p,v in rows]
 passed=0
 for vals in itertools.product(*(range(lim[i]+1) for i in free)):
  x=[0]*n
  for i,v in zip(free,vals):x[i]=v
  for i,row in zip(piv,M):
   y=row[-1]-sum(row[j]*x[j] for j in free)
   if y.denominator!=1 or y<0 or y>lim[i]:break
   x[i]=int(y)
  else:
   for i,j in itertools.combinations(range(N),2):
    hn=sum(a and b for a,b in zip(A[i],A[j]))
    cn=hn+sum(f*v[i]*v[j] for f,(_,_,v) in zip(x,rows))
    if cn>(10 if A[i][j] else 8):break
   else:
    I=[i for i,z in enumerate(x) if z]
    if any(sum(a*b for a,b in zip(rows[i][2],rows[j][2]))>6 for i,j in itertools.combinations(I,2)):continue
    for i in range(N):
     nei=[j for j in range(N) if A[i][j]]
     e=sum(A[j][k0] for j,k0 in itertools.combinations(nei,2))
     c=sum(f*v[i]*sum(v[j] for j in nei) for f,(_,_,v) in zip(x,rows))
     T=73-k[i]//2
     l=T-e-c
     if not 0<=l<=k[i]*(k[i]-1)//2 or c+2*l>7*k[i]:break
    else:passed+=1
 return ('ALLOWED' if passed else 'NO_POP'),passed

records=[]
for row in open('/tmp/even-16-20.in'):
 a=list(map(int,row.split())); r=a[0];k=tuple(a[1:r+1])
 for i in range(a[r+1]):
  records.append((r,k,tuple(a[r+2+4*i:r+6+4*i])))
masks=[]; j=0; count=Counter()
for line in open('/tmp/exc20all.out'):
 if line.startswith('mask '):
  masks.append(int(line.split()[1]));continue
 r,k,q=records[j]; j+=1
 if not masks: continue
 sc,H,V,P=D[r]
 def dot(a,b):return sum(x*y for x,y in zip(a,b))
 def inner(a,b):
  z=2*dot(a,b)-sum(a[i]*b[i+1]+b[i]*a[i+1] for i in range(r-2))
  return z-a[2]*b[r-1]-b[2]*a[r-1]
 R=[v for v in V if 6<=dot(k,v)<=9]
 for mask in masks:
  C=[v for i,v in enumerate(R) if mask>>i&1]; assert len(C)==20
  A=[[inner(a,b)==1 for b in C] for a in C]
  k0=[18-2*dot(k,v) for v in C]
  rows=[]
  for m,p in P:
   vals=[dot(p,v) for v in C]
   if min(vals)<0 or max(vals)>1 or not sum(vals) or sum(vals)%2:continue
   if any(x and not k0[i] for i,x in enumerate(vals)):continue
   rows.append((m,p,vals))
  flag,sol=exact_pop(A,C,k0,rows);count[flag]+=1
 print(r,k,q,len(masks),'profiles sample',len(rows))
 masks=[]
print(count)
