import sys
from math import isqrt
from fractions import Fraction as F
from itertools import product
fh=sys.stdin
while h:=fh.readline():
 r,sc,n=map(int,h.split())
 H=[list(map(int,fh.readline().split())) for _ in range(r)]
 V=[list(map(int,fh.readline().split())) for _ in range(n)]
 if r!=8:continue
 def rec(k,nn):
  i=len(k)
  if i==r:
   if nn%sc or nn//sc%2 or nn<95*sc:return
   norm=nn//sc
   # t=s/2, hence 2||t||² = sum_i (t.v_i)
   C=[sum(sum(a*b for a,b in zip(k,v))==j for v in V) for j in range(10,15)]
   if sum((10+i)*c for i,c in enumerate(C))<2*norm:return
   opts=[q for q in product(*(range(c+1) for c in C)) if 19<=sum(q)<=36 and sum((10+i)*j for i,j in enumerate(q))==2*norm]
   if opts:print(k,norm,C,len(opts),sorted(set(sum(x) for x in opts)),opts)
   return
  L=sum(k[j]*H[i][j] for j in range(i))
  for x in range(isqrt((252*sc-nn)//H[i][i])+1):
   q=nn+2*L*x+H[i][i]*x*x
   if q>252*sc:break
   rec(k+(x,),q)
 rec((),0)
