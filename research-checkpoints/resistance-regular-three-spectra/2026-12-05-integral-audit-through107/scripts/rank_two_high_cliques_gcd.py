from itertools import product
from math import gcd,isqrt
import json,ast,sys
from rank_two_coupled_gcd import solve_linear

def analyze(row,j):
 n,d,e,roots,ms,H=row
 r=[x for x in roots if x!=j]
 A=sum(r);P=r[0]*r[1];den=(j-r[0])*(j-r[1])
 sign=1 if den>0 else -1;g=gcd(n,P);F=n//g;S=F*abs(den)
 a,b=[sign*(F*(t*t+t-A*t+P)-P//g) for t in (d,e)]
 L=n-H
 if a<0 or not 0<b<=50 or L*a>=S:return ['UNHANDLED',a,b,S]
 def pair(c1,c2,v):
  h=sign*v+P//g
  if h%F:return False
  h//=F
  return any(max(0,c1+c2-2*z-(n-2))<=h-(A-c1-c2)*z<=min(c1,c2)-z for z in (0,1))
 proof=[]
 for p in range(1-b,b):
  if not pair(e,e,p):continue
  D=b*b-p*p;rem=D
  while (g0:=gcd(rem,S))>1:rem//=g0
  if isqrt(rem)**2!=rem:proof.append([p,'SQUARECLASS',D,rem]);continue
  basis=[(1,b,p),(1,p,b)]
  V=[]
  for c,q in enumerate((a,b)):
   k=isqrt(q*b)
   for s,t in product(range(-k,k+1),repeat=2):
    z1,z2=b*s-p*t,b*t-p*s
    if z1*s+z2*t!=D*q:continue
    if c and max(abs(z1),abs(z2))>D:continue
    if (c,s,t) in basis or all(pair((d,e)[c],e,z) for z in (s,t)):V.append((c,s,t))
  if not any(c==0 for c,s,t in V):proof.append([p,'NO_LOW']);continue
  def together(u,v):
    c,s,t=u; c2,h,k=v
    num=b*s*h-p*(s*k+t*h)+b*t*k
    return num%D==0 and pair((d,e)[c],(d,e)[c2],num//D)
  cand=[u for u in V if u not in basis and all(together(u,v) for v in basis)]
  # Small bounded exact maximal-clique search. All actual distinct
  # profiles extend to a maximal compatible set.
  if len(cand)>22:
    proof.append([p,'TOO_MANY_TYPES',len(cand)]);continue
  tests=[]
  for bits in range(1<<len(cand)):
    opt=[v for i,v in enumerate(cand) if bits>>i&1]
    if any(not together(u,v) for i,u in enumerate(opt) for v in opt[i+1:]):continue
    if any(all(together(v,u) for u in opt) for i,v in enumerate(cand) if not(bits>>i&1)):continue
    prof=opt+[v for v in basis if together(v,v)]
    if not prof:
      tests.append(['EMPTY',[]]);continue
    rhs=[L,H-2,-b-p,-b-p,S*b-b*b-p*p,S*p-2*b*p,S*b-b*b-p*p]
    cols=[(1-c,c,s,t,s*s,s*t,t*t) for c,s,t in prof]
    bounds=[(0,((L,H-2)[v[0]] if together(v,v) else 1)) for v in prof]
    flag,solution=solve_linear(cols,rhs,bounds)
    if flag=='UNIQUE':
      if all(x.denominator==1 and lo<=x<=hi for x,(lo,hi) in zip(solution,bounds)):
        flag='RETAIN'
      else:
        flag='BAD_UNIQUE'
    tests.append([flag,prof])
  proof.append([p,'RETAIN' if any(t[0] in ('RETAIN','FREE') for t in tests) else 'CLIQUE_MOMENTS',tests])
 return ['CLOSED' if all(x[1] not in ('RETAIN','TOO_MANY_TYPES') for x in proof) else 'RETAIN',a,b,S,proof]
if __name__=='__main__':
 x=ast.literal_eval(sys.argv[1]) if len(sys.argv)>1 else (105,24,26,(3,20,28),(2,19,83),95)
 print(json.dumps([x,analyze(x,x[2+1][0])],separators=(',',':')))
