from fractions import Fraction as F
from itertools import product
H,L,C=122,172,1988
slack=F(376156,7)-27*C;off=F(244,7)
def counts(vals,N,lo,hi):
 d=[k for k in vals if k not in (lo,hi)]
 def rec(i,limits,a):
  if i<len(d):
   k=d[i];v=(k-lo)*(k-hi)
   for n in range(limits//v+1):
    yield from rec(i+1,limits-n*v,a+[(k,n)])
   return
  left=N-sum(n for k,n in a)
  c=C-sum(k*n for k,n in a)
  r=c-lo*left
  if r%2==0 and 0<=r<=2*left:
   yield dict(a+[(lo,left-r//2),(hi,r//2)])
 yield from rec(0,int(slack),[])
idx=0; margin=None
for hi,lo in product(counts(range(10,21,2),H,16,18),counts(range(1,26,2),L,11,13)):
 E=sum(n*(k-16)*(k-18) for k,n in hi.items())+sum(n*(h-11)*(h-13) for h,n in lo.items())
 if E>slack:continue
 z=slack-E; budget=126*z
 g=sum(n for k,n in hi.items() if k>=18)
 f=sum(n for h,n in lo.items() if h>=13)
 sH=sum(n*(24*k-384-off) for k,n in hi.items() if k>=18)-sum(n*(k-18)*(26-k) for k,n in hi.items() if k>18)-sum(n*(11-h)*h for h,n in lo.items() if h<11)
 sL=sum(n*(325-23*h-off) for h,n in lo.items() if h>=13)+sum(n*(16-k)*k for k,n in hi.items() if k<16)+sum(n*(h-13)*(25-h) for h,n in lo.items() if h>13)
 above=max(sH,-z*g/H)
 below=min(sL,z*f/L)
 need=above*above/g+(-z-above)**2/(H-g)+below*below/f+(z-below)**2/(L-f)
 gap=need-budget
 assert gap>0
 margin=gap if margin is None else min(margin,gap)
 idx+=1
assert idx==585 and margin>0
print(f"degree histograms {idx}, exact minimal spectral contradiction {margin}")
print("C=1988 impossible; even cut at most 1986.")
