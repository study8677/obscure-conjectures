"""Given orbit/degree filter rows, test exact integer low-projection occupancies."""
from itertools import combinations,product
from collections import Counter,defaultdict
from e8_center_187 import ip
pairs=list(combinations(range(8),2));n=len(pairs)
p=[tuple(2*int(i in uv) for i in range(8)) for uv in pairs]
q=[tuple(1-a for a in r) for r in p]
N=[sum(1<<j for j,v in enumerate(pairs) if u!=v and set(u)&set(v)) for u in pairs]
W=[]
for x,y in product(range(3),repeat=2):W.append((x,y))
cnt=Counter()
for z in open('E8_EVEN24_INDEPENDENT.out'):
 cut,s=map(int,z.split()[:2]);take=((1<<28)-1)^cut
 C=[i for i in range(28) if take>>i&1]
 f=[i for i in range(28) if cut>>i&1]
 state=[q[i] if s>>i&1 else p[i] for i in C]
 target=[15-((N[i]^((take^s) if s>>i&1 else s))&take).bit_count() for i in C]
 # Components use base 17, with no carries (each coordinate total <=16).
 def word(a):return sum(x*17**i for i,x in enumerate(a))
 profiles=[v for j in f for v in (p[j],q[j])]
 V=[];hs=[]
 for j in f:
  A=[ip(p[j],u)//4 for u in state];B=[ip(q[j],u)//4 for u in state]
  assert all(a+b==1 for a,b in zip(A,B))
  hs.extend([sum(A),sum(B)])
  V.append([(x*word(A)+y*word(B),(x,y)) for x,y in W if not(x and sum(A)>14) and not(y and sum(B)>14)])
 L=defaultdict(list)
 for a,u in V[0]:
  for b,v in V[1]:L[a+b].append(u+v)
 t=word(target)
 feasible=False
 for a,u in V[2]:
  for b,v in V[3]:
   for pre in L.get(t-a-b,()):
    o=pre+u+v
    if sum(o)!=10:continue
    if any(o[i]==2 and (o[i^1] or 1+hs[i]+sum(o[j] for j in range(8) if ip(profiles[i],profiles[j])==4)!=14)
           for i in range(8)):continue
    feasible=True
    print(cut,s,*o)
 cnt[(cut,feasible)]+=1
print(sorted(cnt.items()),file=__import__('sys').stderr)
