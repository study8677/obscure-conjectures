from itertools import combinations,permutations,product
from math import gcd,isqrt

def det(R):
 A=[list(x)for x in R];last=1;sgn=1
 for i in range(len(A)-1):
  j=next((j for j in range(i,len(A))if A[j][i]),None)
  if j is None:return 0
  if j!=i:A[i],A[j]=A[j],A[i];sgn=-sgn
  v=A[i][i]
  for r in range(i+1,len(A)):
   for c in range(i+1,len(A)):
    A[r][c]=(v*A[r][c]-A[r][i]*A[i][c])//last
  last=v
 return sgn*A[-1][-1]
def comps(total,k):
 if not k:
  if not total:yield ()
  return
 for a in range(total+1):
  for b in comps(total-a,k-1):yield (a,)+b
ix=list(combinations(range(5),2))
def types(G):
    M=[row[:4]for row in G[:4]]
    D=det(M)
    assert D>0
    adj=[[(-1)**(i+j)*det([[M[r][c]for c in range(4)if c!=i]for r in range(4)if r!=j])for j in range(4)]for i in range(4)]
    a=adj[3][3];V=[]
    for x,y,z in product(range(-7,28),repeat=3):
        u=(x,y,z)
        b=2*sum(adj[3][i]*u[i]for i in range(3))
        c=sum(adj[i][j]*u[i]*u[j]for i in range(3)for j in range(3))
        for h in (26,27):
            disc=b*b-4*a*(c-h*D)
            if disc<0:continue
            r=isqrt(disc)
            if r*r!=disc:continue
            for num in set((-b-r,-b+r)):
                if num%(2*a):continue
                t=num//(2*a);v=-x-y-z-t
                w=(x,y,z,t,v)
                if all(-7<=v<=isqrt(h*G[i][i])for i,v in enumerate(w)):V.append((h,w))
    return D,adj,V

from collections import Counter

n=294;d,h=45,46;a,b,c=1,42,49
assert b*c%n==0 and b*c//n==7
norm=lambda d:d*d+(1-b-c)*d+b*c-7
assert (norm(d),norm(h))==(26,27)
assert isqrt(26*27)==26
assert 4*7<33 and 5*7>33
assert 33-4*7==5 and 33-3*7==12
assert (35-33)*33//12==5 and n%5
count=Counter();test=0
for H in range(6):
 for S in range(6):
  for m in comps(S,10):
   G=[[26+(i<H) if i==j else -7 for j in range(5)]for i in range(5)]
   for (i,j),x in zip(ix,m):G[i][j]+=x;G[j][i]+=x
   if det(G):continue
   K=[(-1)**i*det([[G[r][c]for c in range(5)if c!=i]for r in range(1,5)])for i in range(5)]
   if all(x<0 for x in K):K=[-x for x in K]
   if not all(x>0 for x in K):continue
   assert len(set(K))==1
   count[H]+=1
   key=tuple(G[i][j]for i,j in ix)
   keys=[tuple(G[p[i]][p[j]]for i,j in ix)for p in permutations(range(5))if all((i<H)==(p[i]<H)for i in range(5))]
   if key!=min(keys):continue
   D,A,V=types(G)
   assert sorted(V)==sorted((G[i][i],tuple(G[j][i]for j in range(5)))for i in range(5))
   print('Canonical anchor:',H,key,'determinant',D,'types',len(V))
   test+=1
assert test==6 and dict(count)=={0:22,2:10,4:6}
print('All',sum(count.values()),'labeled anchor matrices checked; 6 canonical types.')
print('The five vector multiplicities must be equal, but 5 does not divide 294.')
print('The order-294 degree-45/46 spectrum is excluded.')
