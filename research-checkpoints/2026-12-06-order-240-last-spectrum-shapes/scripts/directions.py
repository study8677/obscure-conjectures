import sys
from math import isqrt
from itertools import product
from collections import Counter
dl,dh=map(int,sys.argv[1:])
mn,mx=dl+1,dh+1
qlo,qhi=(dl+2)//2,(dh+2)//2
fh=sys.stdin
while h:=fh.readline():
 r,sc,n=map(int,h.split())
 H=[list(map(int,fh.readline().split())) for _ in range(r)]
 V=[list(map(int,fh.readline().split())) for _ in range(n)]
 maxsize=r*(r+1)//2
 maxnorm=sc*(dh+2)*maxsize//4
 minnorm=(sc*(dl+2)*mn+3)//4
 stat=Counter()
 def rec(k,nn):
  i=len(k)
  if i==r:
   if nn<minnorm or (2*nn)%sc:return
   if any((2*sum(a*b for a,b in zip(k,u)))%sc for u in H):return
   norm=2*nn//sc
   C=[0]*(qhi-qlo+1)
   for v in V:
    t=sum(a*b for a,b in zip(k,v))
    if qlo<=t<=qhi:C[t-qlo]+=1
   if sum((qlo+i)*c for i,c in enumerate(C))<norm:return
   opts=[q for q in product(*(range(c+1) for c in C)) if mn<=sum(q)<=maxsize and sum((qlo+i)*j for i,j in enumerate(q))==norm]
   if opts:
    stat.update(sum(x) for x in opts)
    print(r,*k,len(opts),*(u for v in opts for u in v))
   return
  L=sum(k[j]*H[i][j] for j in range(i))
  for x in range(isqrt((maxnorm-nn)//H[i][i])+1):
   q=nn+2*L*x+H[i][i]*x*x
   if q>maxnorm:break
   rec(k+(x,),q)
 rec((),0)
 print('stats',r,dict(sorted(stat.items())),file=sys.stderr)
