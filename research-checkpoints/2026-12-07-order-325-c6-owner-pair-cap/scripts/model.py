from fractions import Fraction as F
from itertools import combinations,product

M=39; HH=84; L=241
starB=(7,9,11,13);cpK=(4,5,6,7)
params=[]
for b in starB:
 c=F(b,b+1); t=(2*b+M*c-b+F(b,b+1)*8*(b-1)-9*b-F((M-9)*M,325)*c)/(M-14)
 # last coordinate e is angular trace per projected low.
 loc=[(k-F(k*k,b+1),F(k,b+1),k,k-F(k*k,b))for k in range(1,b+1) if k-F(k*k,b+1)<=3]
 params.append((f'S{b}',b,b,c,t,8*(b-1),loc))
for k in cpK:
 params.append((f'C{k}',2*k,k+1,F(1),F(97,125),28,[(F(1),F(1),2*k,F(0)),(F(k+1,4),F(1,2),k,F(1))]))
def counts(n,start=0):
 if start==len(params):
  if n==0:yield ()
  return
 for k in range(n//params[start][1]+1):
  for tail in counts(n-k*params[start][1],start+1):yield k,*tail
P=[]
for c in counts(84):
 cost=sum(x*v[3]for x,v in zip(c,params)); t=sum(x*v[4]for x,v in zip(c,params))
 if cost<=F(325,M) and t<=6:P.append(c)
def patterns(c):
 groups=[(j,v)for j,v in enumerate(c)if v]
 comp=[i for i,(j,v) in enumerate(groups)for _ in range(v)]
 cost=sum(x*params[j][3]for j,x in groups);R=F(325,M)-cost
 r=sum(x*params[j][2]for j,x in groups)
 slots=[[t for t in params[j][6]] for j,x in groups]
 K=len(groups); Z=(F(0),*([F(0)]*(2*K)))
 Y=set()
 for n in range(4):
  for inds in sorted({tuple(comp[i]for i in J) for J in combinations(range(len(comp)),n)}):
   for rec in product(*(slots[i] for i in inds)):
    if {groups[i][0] for i,x in zip(inds,rec) if groups[i][0]>=4 and x[3]==1} >= {4,6}:continue
    q,s,k,e=tuple(sum(x[j]for x in rec)for j in range(4))
    if q>3 or k%2 or (1-s)**2>R*(3-q):continue
    a=[F(0)]*K;b=a[:]
    for i,x in zip(inds,rec):a[i]+=x[1];b[i]+=x[3]
    paired=(any(groups[i][0]==6 and v[3]==1 for i,v in zip(inds,rec))
            and any(groups[i][0]>=4 and v[3]==0 for i,v in zip(inds,rec)))
    if paired and R<2:
     if any(groups[i][0]==6 and v[3]==0 for i,v in zip(inds,rec)):continue
     if R<F(6,5) and c[6]>=2:continue
    Y.add((q,*a,*b,-int(paired)))
 Y=sorted(Y)
 rhs=[L,*[x*(M*params[j][3]-params[j][1]) for j,x in groups]]
 lo=[x*params[j][5] for j,x in groups]
 nt=c[4]+c[5]
 cap=max(min(4*nt-2*a,16+a) for a in range(nt+1)) if R<2 else 241
 lo.append(-cap)
 qmax=9*r+25*6+F((M-9)*M,325)*cost-2*HH
 return Y,rhs,lo,qmax
