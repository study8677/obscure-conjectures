from fractions import Fraction as F
from collections import Counter
from pathlib import Path
from functools import lru_cache
import json
from weights2 import model
bands=(24,29,34,39,44,49,54,59,64,83)
@lru_cache(None)
def data(q):
 D=list(map(int,Path(f'dp{q}.txt').read_text().split()));assert len(D)==83*9*222
 return D
def value(r,p,m,cap):
 return data(cap)[(r*9+p)*222+m]
@lru_cache(None)
def nine(a,b,p,N,f,Dmax):
    for q in range(0,a+1):
      if q>=5 and q*f>b and (q>18 or q+f+(q*f+b-1)//b>28):continue
      H=min(a,Dmax,28-q-f if q>=5 else Dmax)
      Q=min(a,Dmax,a-q+1)
      for h in range(b+1):
         G=h*min(H,q)+(b-h)
         if G<q*f:continue
         ds=sorted([H]*h+[Q]*(b-h),reverse=True)
         if sum(ds[:p])+sum(min(9,z)for z in ds[p:])<N:continue
         if (a-q)*(f-1)+G<N:continue
         return True
    return False
def go(R):
 final=[];ct=Counter()
 for a,b,p,N,k in R:
    v=a+b;cap=next(w for w in bands if w>=v)
    C=F(a*b,v)
    if int(C*10**6)+value(83-v,8-p,221-N,cap)>12000000:
        ct['largest']+=1;continue
    _,C,D,f,g,L=model(a,b)
    if k==9 and not nine(a,b,p,N,f,18):
        ct['nine']+=1;continue
    if k==18 and not nine(b,a,p,N,g,18):
        ct['nine']+=1;continue
    final.append([a,b,p,N,k])
 return final,ct
if __name__=='__main__':
 R=json.loads(Path('neg-hull-left.json').read_text())
 L,ct=go(R)
 print(ct,len(L),'sizes',sorted(Counter(x[0]for x in L).items()),flush=True)
 print('shape ranges',min(x[0]+x[1]for x in L),max(x[0]+x[1]for x in L),min(x[4]for x in L),max(x[4]for x in L),flush=True)
 print('p',sorted(Counter(x[2]for x in L).items()),flush=True)
 Path('band-left.json').write_text(json.dumps(L,separators=(',',':'))+'\n')
