from functools import lru_cache
from itertools import product
import json
from collections import Counter
from screen import F,model
def dot(w,v):
    return sum(x*y for x,y in zip(w,v,strict=True))
def rows(s,N,k):
    X,D,*_=model(s)
    A=sorted({(1,a,b,-e,-x2)for a,b,m,e,x2 in X})
    U=187-2*N+9*(s+6)-5*D
    V=41*D+F(5,9)*D*D-(172-N)
    return A,(152,s*k-N,6*(45-k)-N,-U,-V)
def adjust(n,p):return n-(n-p)%2
@lru_cache(None)
def parity_cap(a,b,m,K,f,c,p):
    low=f+(p-f)%2
    U=a*adjust(f-1,p)
    u=adjust(min(b,36,K),p)
    for q in range(1,a+1):
     for h in range(low,u+1,2):
      if q>=7 and 2*(K-9)-c>0 and (q-6)*(2*(K-9)-c)**2>q*(q-1)*c*c:continue
      for j in range(min(q,m)+1):
       if j and h<10:continue
       if not j and h>9:continue
       U=max(U,j*h+(q-j)*min(h,adjust(8 if j==m else 9,p))+(a-q)*adjust(f-1,p))
    return U
def neg_x(s):
 t=6;v=s+t;D=F(36,5)-F(t*s,v)
 out=[]
 for a,b,c,d in product(range(5),repeat=4):
    m=a+b+c+d
    if not b or d or c<2 or m>4:continue
    A=a-b;B=c-d
    e=m-F((A-B)**2,v);x=1-F(t*A+s*B,v)
    if x*x<=D*(4-e):out.append((a,b,c,d))
 return out
def incidence(s,m,N,f,p):
    t=6;a=f+(p-f)%2;b=adjust(f-1,p)
    out=[]
    for q in range(1,s+1):
       if q>=5 and q+a+(q*a+t-1)//t>21:continue
       P=adjust(min(s,36,21-q-a if q>=5 else 36),p)
       Q=adjust(min(s,36,s-q+1),p)
       for h in range(t+1):
          G=h*min(P,q)+t-h
          if G<q*a:continue
          ds=sorted([P]*h+[Q]*(t-h),reverse=True)
          deg=min(h*P+(t-h)*Q,sum(ds[:m])+sum(min(adjust(9,p),x)for x in ds[m:]))
          if min(deg,b*(s-q)+G)>=N:out.append((q,h))
    return out
def go():
 data=[tuple(map(int,x.split()))for x in open('survivors.txt')]
 dual={tuple(k):w for k,w in json.load(open('duals.json'))}
 for (s,N,k),w in dual.items():
    A,b=rows(s,N,k)
    assert len(w)==5 and all(type(z)is int for z in w)
    assert min(w[3:])>=0 and all(dot(w,x)<=0 for x in A)and dot(w,b)>0
 kept=Counter();out=[];stats=Counter()
 for s,m,N,k,f,g in data:
    _,_,_,_,cx,cy=model(s)
    for p in (0,1):
      if N%2 or s*p%2:continue
      if N>parity_cap(s,6,m,k,f,cx,p)or N>parity_cap(6,s,m,45-k,g,cy,p):continue
      stats['parity']+=1
      if k<9:
          assert 70<=s<=72 and g==2 and f==3
          if p:
              assert N>s+5
          else:
              assert neg_x(s)==[(0,1,2,0)]
              assert 6*(45-k)-N<2*max(s-1,N-s*k)
          stats['low-k']+=1;continue
      if (s,N,k)in dual:
          stats['dual']+=1;continue
      if k==9:
          ok=incidence(s,m,N,f,p)
          if not ok:stats['incidence']+=1;continue
          if p==0 and g==2 and s>50:
              assert neg_x(s)==[(0,1,2,0)]
              assert s-(216-N)//2>=18
              stats['tail']+=1;continue
      else:ok=[]
      kept[k]+=1;out.append([s,m,N,k,f,g,p,ok])
 print(stats,kept,flush=True)
 for k in sorted(kept):
     z=[x for x in out if x[3]==k]
     print(k,len(z),min(x[0]for x in z),max(x[0]for x in z),sorted({x[6]for x in z}),flush=True)
 return out,stats

