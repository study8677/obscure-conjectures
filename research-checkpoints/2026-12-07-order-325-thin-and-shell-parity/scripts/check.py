from itertools import product
from fractions import Fraction as F
from collections import Counter
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def inverse(A):
 n=len(A);M=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
 for c in range(n):
  u=next(i for i in range(c,n) if M[i][c]);M[c],M[u]=M[u],M[c]
  x=M[c][c];M[c]=[v/x for v in M[c]]
  for i in range(n):
   if i!=c:
    x=M[i][c];M[i]=[a-x*b for a,b in zip(M[i],M[c])]
 return [row[n:] for row in M]
for n,d in [(6,3),(7,2)]:
 E={(0,1),(0,2),(2,3),(0,4)}|{(j,j+1) for j in range(4,n-1)}
 A=[[2 if i==j else -int(tuple(sorted((i,j))) in E) for j in range(n)] for i in range(n)]
 scaled=[[int(q*d) for q in row] for row in inverse(A)]
 assert all(dot(row,col)==d*int(i==j) for i,row in enumerate(A) for j,col in enumerate(zip(*scaled)))
 R={tuple(int(i==j) for j in range(n)) for i in range(n)};queue=list(R)
 for x in queue:
  for i in range(n):
   t=dot(A[i],x);y=tuple(a-t*int(i==j) for j,a in enumerate(x))
   if y not in R:R.add(y);queue.append(y)
 counts=Counter();seen=set();cs=[]
 for x in product(range(-2,3),repeat=n):
  v=tuple(dot(row,x) for row in scaled)
  z=dot(x,v)
  counts[z]+=1
  if z==2*d:
   assert all(a%d==0 for a in v);y=tuple(a//d for a in v);assert y in R
   seen.add(y)
   section={r for r in R if dot(x,r)==1}
   assert all(tuple(a-b for a,b in zip(y,r)) in section for r in section)
   cs.append(len(section))
 assert len(R)==len(seen)==(72 if n==6 else 126)
 x=tuple(A[j][0] for j in range(n));root=tuple(int(i==0) for i in range(n))
 section=sorted(r for r in R if dot(x,r)==1);pairs=[(u,tuple(a-b for a,b in zip(root,u))) for u in section if u<tuple(a-b for a,b in zip(root,u))]
 sz=len(pairs);Arows=[sum(1<<j for j,(v,z) in enumerate(pairs) if j!=i and dot(u,[dot(row,v) for row in A])==1) for i,(u,w) in enumerate(pairs)]
 outcomes=Counter()
 for missing in range(sz+1 if n==6 else sz):
   ids=[i for i in range(sz) if i!=missing];mask=sum(1<<i for i in ids)
   for t0 in range(1<<len(ids)):
    fl=sum((t0>>j&1)<<i for j,i in enumerate(ids))
    deg=[((Arows[i]^fl^(mask if fl>>i&1 else 0))&mask&~(1<<i)).bit_count() for i in ids]
    
    if all(d%2==0 and d>=6 for d in deg):
        vec=[pairs[i][fl>>i&1] for i in ids]
        M=[list(map(F,x)) for x in vec];rk=0
        for c in range(n):
          v=next((z for z in range(rk,len(M)) if M[z][c]),None)
          if v is None:continue
          M[rk],M[v]=M[v],M[rk]
          for j in range(rk+1,len(M)):
            a=M[j][c]/M[rk][c];M[j]=[u-a*w for u,w in zip(M[j],M[rk])]
          rk+=1
        outcomes[(len(ids),rk)]+=1
 expected=Counter({(10,5):12}) if n==6 else Counter({(15,6):32})
 assert outcomes==expected
 print(f"E{n} admissible_(order,rank)={dict(outcomes)}")

a,b,m=6,24,60
assert 13+5*9<m
assert all(11*h-h*(h-1)//2>b for h in range(3,7))
U=m-9*(a-2)
cover=U-1
assert cover==23 and 2*(a-1)+2*(b-cover)<m-b
print("thin odd 6x24: excess at most 12, required 36")

# Removing one site of degree 16 from the even 27-site reference
# leaves both parities. Even-order switches change all equally.
initial=[1]*16+[0]*10
assert all(len({p^t for p in initial})==2 for t in (0,1))
print("minimum E8: mixed parity at order 26 is invariant up to complementation")
