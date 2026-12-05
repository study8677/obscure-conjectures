"""Exact mixed-color moments in a maximum-volume all-high rank-three basis."""
from itertools import product,permutations
from math import gcd,isqrt
from collections import Counter
import ast,sys,json

def det(G):
 return sum((-1)**k*G[0][k]*(G[1][(k+1)%3]*G[2][(k+2)%3]-G[1][(k+2)%3]*G[2][(k+1)%3])*(1 if k!=1 else -1) for k in range(3))

def det2(u,v):
 return u[0]*v[1]-u[1]*v[0]
def ad(G):
 return [[(-1)**(i+j)*det2(*[[G[r][c] for c in range(3) if c!=i]for r in range(3) if r!=j])
          for j in range(3)] for i in range(3)]
def dot(c,d):
 return sum(x*y for x,y in zip(c,d))
def matmul(A,v):
 return tuple(dot(r,v) for r in A)

def search(row,j):
 n,d,e,roots,ms,H=row
 a0,b0=[x for x in roots if x!=j]; P=a0*b0;A=a0+b0;den=(j-a0)*(j-b0)
 sgn=1 if den>0 else -1; g=gcd(P,n);F=n//g
 lo,hi=[sgn*(F*(v*v+v-A*v+P)-P//g) for v in (d,e)]
 S=F*abs(den)
 if min(lo,hi)<=0 or (n-H)*lo>=S or hi>30:return {'unhandled':True}
 L=n-H
 ps=list(permutations(range(3)))
 counts=Counter(); open_g=[]; proofs=[]
 def pair(d1,d2,z):
    y=sgn*z+P//g
    if y%F:return False
    c=y//F
    return any(max(0,d1+d2-2*edge-(n-2))<=c-(A-d1-d2)*edge<=min(d1,d2)-edge for edge in (0,1))
 pairlist=[x for x in range(1-hi,hi) if pair(e,e,x)]
 for (x,y,z) in product(pairlist,repeat=3):
    G=((hi,x,y),(x,hi,z),(y,z,hi))
    ts=(x,y,z)
    if any(tuple(G[q[i]][q[j]] for i,j in [(0,1),(0,2),(1,2)])<ts for q in ps):continue
    adj=ad(G)
    D=dot(G[0],[v[0] for v in adj])
    assert D==det(G)
    if D<=0:continue
    rem=D
    while (g0:=gcd(rem,S))>1:rem//=g0
    if isqrt(rem)**2!=rem:counts['SQUARECLASS']+=1;proofs.append([ts,'SQUARECLASS',D,rem]);continue
    counts['BASIS']+=1
    prof=[]
    for q,t in [(lo,d),(hi,e)]:
      lim=isqrt(q*hi); V=[]
      for w in product(range(-lim,lim+1),repeat=3):
        R=matmul(adj,w)
        if dot(R,w)!=D*q:continue
        if t==e and max(map(abs,R))>D:continue
        # Every profile not identical to a mandatory basis value must have a
        # legal pair relation to each mandatory row. Equal geometry need not
        # mean a distinct physical vertex, so preserve the basis rows.
        if t==e and w in G or all(pair(t,e,p) for p in w):
            V.append(w)
      prof.append(V)
    if not prof[0] or not prof[1]:counts['EMPTY']+=1;proofs.append([ts,'EMPTY']);continue
    for z0 in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1),(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]:
      obj=S*dot(z0,matmul(G,z0))-sum(dot(z0,w)**2 for w in G)
      vals=[sorted({dot(z0,w)**2 for w in rows}) for rows in prof]
      m=obj-L*vals[0][0]-(H-3)*vals[1][0]
      size=L*(vals[0][-1]-vals[0][0])+(H-3)*(vals[1][-1]-vals[1][0])
      g=gcd(*[a-t[0] for t in vals for a in t])
      if not 0<=m<=size:
        counts['BOUNDS']+=1;proofs.append([ts,'BOUNDS',z0,m,size]);break
      if g and m%g:
        counts['CONGRUENCE']+=1;proofs.append([ts,'CONGRUENCE',z0,m,g]);break
    else:
      open_g.append((ts,[len(v) for v in prof],prof))
 return {'diag':[lo,hi],'scale':S,'counts':dict(counts),'proofs':proofs,'open':open_g}
if __name__=='__main__':
 row=ast.literal_eval(sys.argv[1]) if len(sys.argv)>1 else (99,15,16,(3,11,18),(3,21,74),87)
 out=search(row,row[3][0])
 print(json.dumps(out,separators=(',',':')))
