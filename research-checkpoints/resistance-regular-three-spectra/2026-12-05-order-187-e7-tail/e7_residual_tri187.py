"""Exact residual Gram compatibility and conditional low-row degree certificates."""
from e7_projection_tri187 import *
from fractions import Fraction as Q
from collections import Counter

def conditions(m,mask,P):
 n=len(P);L=Q(m-14,16);U=Q(19,2)
 inv00,inv01,inv11=1/(U-L),-1/(U-L),U/(L*(U-L))
 Z={q:tuple(sum(a*b for a,b in zip(t,q)) for t in B) for d,f,j,q,k in P}
 def ip(a,b):return sum(x*y for x,y in zip(a,b))
 t=[(1-Q(j,D),1-Q(j,D)-Q(k,16)) for d,f,j,q,k in P]
 def cor(v,w):
  return inv00*v[0]*w[0]+inv01*(v[1]*w[0]+v[0]*w[1])+inv11*v[1]*w[1]
 A=[Q(3)-Q(x[1],D)-cor(y,y) for x,y in zip(P,t)]
 C=[]
 for i,(d,f,j,q,k) in enumerate(P):
  bad=[];on=[];off=[]
  for l,(d2,f2,j2,q2,k2) in enumerate(P):
   v=Q(ip(q,Z[q2]),D)+cor(t[i],t[l])
   yes=[x for x in (0,1) if min(A[i],A[l])>=0 and (x-v)**2<=A[i]*A[l]]
   if not yes:bad.append(l)
   if yes==[1]:on.append(l)
   if 1 in yes:off.append(l)
  R=[]
  deg=14-sum(d)-k
  if bad:R.append((dict.fromkeys(bad,1),int(i in bad)))
  if on:R.append((dict.fromkeys(on,1),deg+int(i in on)))
  R.append((dict.fromkeys(off,-1),-deg-int(i in off)))
  C.append(R)
 return C,A
def run(mode,path):
 rec=iter(map(json.loads,open(path))) if mode=='verify' else None
 cap={(m,a):v for m,a,_,_,v in map(json.loads,open('E7_PROJECTED_TRI.jsonl'))}
 for row in open('E7_SHAPES.out'):
  m,a,n=map(int,row.split())
  if cap[m,a] is not None:continue
  E,U,N=system(m,a);P=system(m,a,True)
  C,A=conditions(m,a,P)
  base=list(U); remaining=set(range(N))
  certs=[]
  if rec:
   mm,aa,results,last=next(rec);assert (mm,aa)==(m,a)
   for i,v in results:
    assert i in remaining
    assert verify((E,base+[({i:-1},-1)]+C[i],N),v)
    remaining.remove(i);base.append(({i:1},0))
   if last is not None:assert verify((E,base,N),last)
   continue
  last=None
  while True:
   last=find((E,base,N))
   if last is not None:break
   changed=False
   for i in sorted(remaining):
    v=find((E,base+[({i:-1},-1)]+C[i],N))
    if v is not None:
     certs.append((i,v));changed=True;remaining.remove(i);base.append(({i:1},0))
   if not changed:break
  print(json.dumps([m,a,certs,last],separators=(',',':')),flush=True)
 if rec is not None:assert next(rec,None) is None
if __name__=='__main__':run(*sys.argv[1:])
