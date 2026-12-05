from itertools import combinations, product
from fractions import Fraction as F
from math import comb

def dot(x,y):return sum(a*b for a,b in zip(x,y))
R=set()
for i,j in combinations(range(8),2):
 for a,b in product((-2,2),repeat=2):
  r=[0]*8;r[i]=a;r[j]=b;R.add(tuple(r))
R.update(r for r in product((-1,1),repeat=8) if r.count(-1)%2==0)
assert len(R)==240 and all(dot(x,x)==8 for x in R)
hist=set()
for u in sorted(R):
 neighbors={v for v in R if dot(u,v)==4}
 assert len(neighbors)==56
 T=set()
 for v in neighbors:
  w=tuple(a-b for a,b in zip(u,v))
  assert w in neighbors and w!=v and dot(v,w)==-4
  if v<w:T.add(tuple(2*a-b for a,b in zip(v,u)))
 assert len(T)==28
 for i,j in product(range(8),repeat=2):
  assert sum(w[i]*w[j] for w in T)==96*(i==j)-12*u[i]*u[j]
print("E8: all 240 marked roots have 28 opposite pairs and tight projected frame bound 6")
for d, b, c, expect in [(24,20,26,(18,16,15,405,13)),(30,26,32,(24,22,21,684,18))]:
 h,lo,n,a=d,d-1,208,2
 v=F(b*c,n)
 P=lambda j: j*j+j-(b+c)*j+b*c-v
 W=lambda j: (a+b+c)*(j*j+j)-(a*b+a*c+b*c)*j+a*b*c-F(a*b*c,n)
 edge=int(P(h)+2*h-b-c+v)
 non=int(P(h)+v)
 offset=h+lo-b-c+v
 mix=max(k for k in range(h+1) if (k-offset)**2<=P(h)*P(lo))
 S=h**3+3*h*h-W(h)
 kmax=int(2*P(h)/(P(h)+offset-mix))
 kmax-=int(S-kmax)%2
 assert (edge,non,mix,S,kmax)==expect
 if d==30: assert P(lo)+v==20

front = {}
for D, C_H, C_N, C_M, S, cases in [(24,18,16,15,405,(1,3)),
                                  (30,24,22,21,684,(0,2,4))]:
 for k in cases:
  H=D-k
  T=(S-k)//2
  need=T-k*C_M
  exc_max=(H*H)//4+2*H if H<=28 else -1
  assert exc_max<need and H+2>C_N+2
  candidates=[]
  for a in range(1,(H+2)//2+1):
   b=H+2-a
   if b>C_H+2:continue
   r_shared=0 if D==24 or 2*a<14 else a-1
   for A in range((b-1)//2+1):
    if A and b>C_N+2:continue
    E=comb(a-1,2)+comb(b-1,2)-A+r_shared
    if E>=need:candidates.append((a,b,A,E))
  front[D,k]=candidates
  print(D,k,"high_triangles_min",need,"exceptional_max",exc_max,"ordinary",candidates)
assert front=={(24,1):[],(24,3):[(3,20,0,172),(4,19,0,156)],
               (30,0):[],(30,2):[(4,26,0,303)],
               (30,4):[(2,26,0,300),(3,25,0,277),(4,24,0,256)]}
for (D,k), candidates in front.items():
 X=15 if D==24 else 21
 T=((405 if D==24 else 684)-k)//2
 for a,b,A,E in candidates:
  assert A==0
  counts=[r for r in range(1,min(b,X+1)+1) if r-F(r*r,b+1)<=3]
  if k*(max(counts)+a-2)+comb(k,2)<T-E:
   print(D,k,a,b,counts,"mask cap")
   continue
  assert (D,k,a,b,E,T)==(30,4,4,24,256,340)
  assert counts==[1,2,3,22]
  assert T-E==k*X
  # Equality in the mixed-edge sum forces no low-low edge and masks of size 21.
  assert max(r+a-2 for r in counts if r != 22)<21
  # Each pair's common neighbors are capped at 20, and the marked high is common.
  common=2*21-23
  assert common+1==20
  projection=F(common+1)-F(22**2,25)
  residual=3-(22-F(22**2,25))
  assert projection>residual>=0
  print(D,k,a,b,counts,"projection",str(projection),"residual",str(residual))
print("Verified lower bounds: 5 and 6 low neighbors per high vertex respectively.")
