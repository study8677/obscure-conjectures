from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import ceil,floor
from collections import Counter
from pathlib import Path
import json
@lru_cache(None)
def model(a,b):
 v=a+b;C=F(a*b,v);D=12-C
 L=4 if v>=26 else 5
 X=[]
 for A0,A1,B0,B1 in product(range(L+1),repeat=4):
  m=A0+A1+B0+B1
  if m>L:continue
  A=A0-A1;B=B0-B1;S=A-B
  if m==5 and abs(S)!=5:continue
  e=m-F(S*S,v);x=1-F(b*A+a*B,v)
  if e<=4 and x*x<=D*(4-e):
    X.append((A,B,m,e,x*x,A0,A1,B0,B1))
 f=1+max([t[7]for t in X if t[6]] or [0])
 g=1+max([t[5]for t in X if t[8]] or [0])
 return X,C,D,f,g,L
@lru_cache(None)
def maxima(a,b,p,N,f,g,ka,kb):
 v=a+b
 def rcap(a,b,f,k):
    ans=min(b,int(23*F(v-1,v)+F(b*b,3*v*v)))
    return min(ans,max(f-1,k))
 da,db=rcap(a,b,f,ka),rcap(b,a,g,kb)
 def cap(a,b):
    return max(j*b+(a-j)*min(b,8 if j==p else 9)for j in range(min(a,p)+1))
 for A in range((N+a-1)//a,da+1):
    if N>cap(a,A):continue
    for B in range((N+b-1)//b,db+1):
       if N>cap(b,B):continue
       if N>B*min(A,145//B,27-B)+(a-B)*A:continue
       if N>A*min(B,145//A,27-A)+(b-A)*B:continue
       return True
 return False
def solve():
 D=json.loads(Path('profiles.json').read_text())
 out=[];stats=Counter()
 for a,b,p,N in D:
  v=a+b;X,C,R,f,g,L=model(a,b)
  if R<0:continue
  U=107-2*N+9*v-F(3,2)*R
  V=23*R+R*R/3-(221-N)
  if V<F((27*R-(221-N))**2,103):continue
  kl=max(ceil(F(N+103*min(x[0]for x in X),a)),27-floor(F(N+103*max(x[1]for x in X),b)))
  ku=min(floor(F(N+103*max(x[0]for x in X),a)),27-ceil(F(N+103*min(x[1]for x in X),b)))
  if N>(f-1)*a:kl=max(kl,f)
  if N>(f-1)*(a-1)+min(b,23):kl=max(kl,9)
  if N>(g-1)*b:ku=min(ku,27-g)
  if N>(g-1)*(b-1)+min(a,23):ku=min(ku,18)
  for k in range(kl,ku+1):
    sa=a*k-N;sb=b*(27-k)-N
    gA=max(abs(sa),9*(a-1)-N*F(a-1,a)+F(sa*sa,103*a))
    gB=max(abs(sb),9*(b-1)-N*F(b-1,b)+F(sb*sb,103*b))
    if gA+gB>103*L or U<(1-F(L,v))*(gA+gB):continue
    stats['trace']+=1
    if not maxima(a,b,p,N,f,g,k,27-k):continue
    out.append((a,b,p,N,k))
 print(stats,'survive',len(out),flush=True)
 print('count sizes',sorted(Counter(t[0]for t in out).items()),flush=True)
 print('levels',sorted(Counter(t[4]for t in out).items()),flush=True)
 Path('weights2.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':solve()
