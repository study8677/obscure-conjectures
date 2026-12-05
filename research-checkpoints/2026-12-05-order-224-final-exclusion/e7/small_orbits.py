import itertools,json,sys
from fractions import Fraction as F
from collections import Counter
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def read():
 with open('roots.txt') as f:
  r,scale,n=map(int,f.readline().split());H=[tuple(map(int,f.readline().split())) for _ in range(r)]
  V=[tuple(map(int,row.split())) for row in f];assert len(V)==n
 with open('profiles.txt') as f:
  rr,n=map(int,f.readline().split());W=[tuple(map(int,row.split()))[1:] for row in f];assert rr==r and len(W)==n
 K=[[2*(i==j) for i in range(r)] for j in range(r)]
 for j in range(r-2):K[j][j+1]=K[j+1][j]=-1
 K[2][r-1]=K[r-1][2]=-1
 return r,scale,H,K,V,W
def model():
 r,scale,H,K,V,W=read();z=(0,0,0,0,0,1,0)
 V=[v for v in V if dot(v,z)==1]
 adj=[]
 for u in V:
  p=[dot(v,[dot(j,u) for j in K]) for v in V]
  assert all(x in (0,1,2) for x in p)
  adj.append(sum(1<<i for i,x in enumerate(p) if x==1))
 return scale,H,K,V,W,z,adj
def orbits():
 scale,H,K,V,W,z,adj=model()
 assert len(V)==27 and all(q.bit_count()==16 for q in adj)
 with open('centers.txt') as f:
  r,s,n=map(int,f.readline().split())
  Z=[tuple(map(int,row.split())) for row in f]
  assert s==scale and n==len(Z)
 assert {u[1:] for u in Z if F(u[0],scale)==F(3,2) and min(u[1:])>=0}=={z}
 needs={21:{(21,0,0)},22:{(12,10,0),(10,10,2)}}
 counts={i:set() for i in needs}
 for row in open('directions.txt'):
  v=list(map(int,row.split()));r=v[0];n=v[r+1];b=v[r+2:];assert len(b)==3*n
  for j in range(0,len(b),3):
   q=tuple(b[j:j+3])
   if sum(q) in counts:counts[sum(q)].add(q)
 assert counts==needs
 ind={v:i for i,v in enumerate(V)};gens=[]
 for i in range(7):
  if z[i]:continue
  perm=[1<<ind[tuple(x-(dot(v,K[i]) if j==i else 0) for j,x in enumerate(v))] for v in V]
  assert all(perm[perm[j].bit_length()-1]==(1<<j) for j in range(len(V)))
  gens.append(perm)
 def act(m,p):
  q=0
  while m:
   b=m&-m;m-=b;q|=p[b.bit_length()-1]
  return q
 seen=set()
 for N in (21,22):
  live=0;total=0
  for D in itertools.combinations(range(27),27-N):
   c=((1<<27)-1)^sum(1<<i for i in D);total+=1
   if c in seen:continue
   q=c;deg=[]
   while q:
    b=q&-q;q-=b;d=(adj[b.bit_length()-1]&c).bit_count()
    if d not in (12,14,16):break
    deg.append(d)
   if q or len(deg)!=N:continue
   # The exact dominance census leaves just these quota lists by size.
   if tuple(deg.count(x) for x in (12,14,16)) not in ({(21,0,0)} if N==21 else {(12,10,0),(10,10,2)}):continue
   orb={c};todo=[c]
   for m in todo:
    for p in gens:
     n=act(m,p)
     if n not in orb:orb.add(n);todo.append(n)
   assert not orb&seen
   seen|=orb;live+=1
   print(N,min(orb),len(orb),tuple(deg.count(x) for x in (12,14,16)),flush=True)
  print('summary',N,total,live,file=sys.stderr)
if __name__=='__main__':orbits()
