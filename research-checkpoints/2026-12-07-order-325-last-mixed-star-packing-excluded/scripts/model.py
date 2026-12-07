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
def patterns(c,extra_dirs=(),pair_edges=0,details=False):
 groups=[(j,v)for j,v in enumerate(c)if v]
 comp=[i for i,(j,v) in enumerate(groups)for _ in range(v)]
 cost=sum(x*params[j][3]for j,x in groups);R=F(325,M)-cost
 r=sum(x*params[j][2]for j,x in groups)
 slots=[[t for t in params[j][6]] for j,x in groups]
 K=len(groups); Z=(F(0),*([F(0)]*(2*K)))
 Y=set(); sigs={}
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
    pair5=sum(groups[i][0]==5 and v[3]==1 for i,v in zip(inds,rec))==2
    squares=[sum(v[1]**2 for i,v in zip(inds,rec) if i==g) for g in range(K)]
    contrasts=[]
    for g,(j,nj) in enumerate(groups):
     if nj<2:continue
     D=nj*squares[g]-a[g]**2
     contrasts.extend((squares[g],-squares[g],D,-D))
    feat=(q,*a,*b,-int(paired),int(pair5),-int(pair5),*contrasts)
    Y.add(feat)
    if details:
     code=[[]for _ in groups]
     for i,v in zip(inds,rec):
      num=v[2] if groups[i][0]<4 else 1+int(v[3])
      code[i].append(num)
     key=tuple(tuple(sorted(cc)+[0]*(groups[g][1]-len(cc))) for g,cc in enumerate(code))
     sigs.setdefault(feat,set()).add(key)
 Y=sorted(Y)
 rhs=[L,*[x*(M*params[j][3]-params[j][1]) for j,x in groups]]
 lo=[x*params[j][5] for j,x in groups]
 nt=c[4]+c[5]
 cap=max(min(4*nt-2*a,16+a) for a in range(nt+1)) if R<2 else 241
 lo.append(-cap)
 lo.extend((pair_edges,-16*pair_edges))
 if R<1:
  for k,(j,x) in enumerate(groups):
   if j==5:lo[k]+=60*pair_edges
 for j,nj in groups:
  if nj<2:continue
  w0=params[j][3];h0=params[j][1];C0=F(25,3)
  lo.extend((nj*(9*w0+30*w0*w0/C0-h0),
             -nj*(34*w0+5*w0*w0/C0-h0),
             nj*(nj-1)*(9*w0-h0),
             -nj*(nj-1)*(34*w0-h0)))
 # A common-direction test vector is a linear combination of
 # group common projections and the residual common projection.
 W=[x*params[j][3] for j,x in groups]+[R]
 Hv=[x*params[j][1] for j,x in groups]+[0]
 NN=len(W); C=F(25,3)
 coeff=[]
 for i in range(NN):
  coeff.append(tuple(int(j==i) for j in range(NN)))
 for i,j in combinations(range(NN),2):
  for sign in (-1,1):
   coeff.append(tuple(int(k==i)+sign*int(k==j) for k in range(NN)))
 coeff.extend(extra_dirs)
 for A in coeff:
  N=sum(a*a*w for a,w in zip(A,W));D=sum(a*w for a,w in zip(A,W));H=sum(a*a*h for a,h in zip(A,Hv))
  lo.extend((9*N+30*D*D/C-H,-34*N-5*D*D/C+H))
 def extra(y):
  s=y[1:1+K]+(1-sum(y[1:1+K]),)
  ans=[]
  for A in coeff:
   q=sum(a*b for a,b in zip(A,s))**2
   ans.extend((q,-q))
  return tuple(ans)
 shaped=[sigs[y] for y in Y] if details else []
 Y=[y+extra(y) for y in Y]
 qmax=9*r+25*6+F((M-9)*M,325)*cost-2*HH
 return (Y,rhs,lo,qmax,shaped,groups,R) if details else (Y,rhs,lo,qmax)
