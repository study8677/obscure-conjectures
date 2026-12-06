from fractions import Fraction as F
from itertools import combinations_with_replacement,product
from math import comb
from scipy.optimize import linprog

def parts():
 for g in range(1,5):
  for p in combinations_with_replacement(range(3,14),g):
   if sum(p)==13:yield p

def node(h,S):
 a,b,c,P,H,M,hh=(4,32,40,22,18,19,30) if h==38 else (4,40,48,28,24,25,38)
 k=c-14;C=F(320,c);g=len(S);X=F(P-1,1+(P-1)*g)
 gamma=1-F(P-1,b-a)-1/C
 inv=[1/(F(1,s)-F(1,b-a)) for s in S]
 shrink=gamma/(1+gamma*sum(inv))
 R=F(H,b-a);J=3-1/C-R
 opts=[]
 for s,j in zip(S,inv):
  cc=F(s,s+1);nu=cc*cc*F(P,b-a);D=cc-cc*cc/C-nu
  part=[]
  for r in range(s+1):
   t=r-F(r*r,s)
   for z in range(M-(s-3) if r else -M,M+1):
    v=F(r,s)-F(z,b-a)-1/C
    b0=F(r,s+1)-cc/C-cc*F(z,b-a)
    if t+b0*b0/D>J:continue
    part.append((r,z,t,v*j,v*v*j,comb(s,r)))
  opts.append(part)
 cols=[]
 def walk(m,a0,sq0,c0,sv,sb):
    j=len(m)
    if j:
        rt=(sq0-F(P-1,1+(P-1)*j)*a0*a0)/(b-a)
        if rt>R:return
        qt=c0+sb-gamma/(1+gamma*sum(inv[:j]))*sv*sv
        if qt>J:return
    if j==g:
        r=[z[0] for z in m]
        if not sum(r):return
        cap=320-(72 if h==38 else 60)
        norm=rt+qt+1/C
        if norm>1:cap=min(cap,int(2/(norm-1)))
        for z in m:cap*=z[5]
        cols.append((r,[q[1] for q in m],cap))
        return
    for z in opts[j]:
        if c0+z[2]<=J:
            walk(m+[z],a0+z[1],sq0+z[1]*z[1],c0+z[2],sv+z[3],sb+z[4])
 walk([],0,0,0,0,0)
 E=[[p[0][i] for p in cols] for i in range(g)]; e=[s*k for s in S]
 for i,s in enumerate(S):
    E.append([p[0][i]*(p[0][i]-1) for p in cols]);e.append(s*(s-1)*(hh-11))
    for j,t in enumerate(S[:i]):
        E.append([p[0][i]*p[0][j] for p in cols]);e.append(s*t*(hh-12))
 G=[[p[0][i]*(M-p[1][i]) for p in cols] for i in range(g)]+[[1]*len(cols)]
 bounds=[s*(s-3) for s in S]+[320-(72 if h==38 else 60)]
 return cols,E,e,G,bounds
