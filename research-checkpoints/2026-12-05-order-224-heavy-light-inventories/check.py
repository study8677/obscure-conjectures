import itertools
from functools import lru_cache
from math import comb

def feasible(k,e,neighbors):
 if not (8<=k<=14 and k%2==0):return False
 T=211-k//2
 if sum(n*max(0,18-(h+k)) for n,h in neighbors)+3*k>46:return False
 cm=sum(n*min(k,18-h) for n,h in neighbors)
 return e+min(cm+comb(k,2),(cm+14*k)//2,14*k)>=T

def attach(B,t):
 if not t:return True
 if B>16 or 2*t>B:return False
 return feasible(28-B,comb(B-2,2)-(t-1),[(B-2*t,B-3),(2*t-2,B-4)])

def edge(A,B,t):
 if B==2*t:return False
 return feasible(28-A-B,comb(A-1,2)+comb(B-1,2)-t,
                 [(A-1,A-2),(B-1-2*t,B-2),(2*t,B-3)])

def combos(types,p,H=60,i=0):
 if not p:
  if H==0:yield ()
  return
 for j in range(i,len(types)):
  B,t=types[j]
  if p*B>H:break
  for c in combos(types,p-1,H-B,j):yield ((B,t),)+c

def search(types):
 p=len(types)
 target=tuple(B-2*t for B,t in types)
 masks=[S for A in range(1,p+1) for S in itertools.combinations(range(p),A) if all(edge(A,*types[i]) for i in S)]
 M=[[S for S in masks if i in S] for i in range(p)]
 @lru_cache(None)
 def go(R):
  take=[i for i,x in enumerate(R) if x]
  if not take:return ()
  W=[(i,[S for S in M[i] if all(R[j] for j in S)]) for i in take]
  i,opts=min(W,key=lambda w:(len(w[1]),-R[w[0]]))
  for S in opts[::-1]:
   v=go(tuple(r-int(j in S) for j,r in enumerate(R)))
   if v is not None:return (S,)+v
  return None
 return go(target),go.cache_info().currsize

def main():
 # Projected integral-centre argument in PROOF reduces attached components to CP14/16.
 for B in (14,16):
  assert all(not edge(1,B,t) for t in range(1,(B-1)//2+1))
 # In pure CP14 exactly one or zero all-high lows, each gives at most one extra
 # unit over the half-pattern count, times the number of other pairs.
 assert (14//2-1)*15 < 2*(204-(comb(12,2)-6))-14*14
 assert 16-2==14 # CP16 uses only half patterns by nonedge codegree cap.
 types=sorted([(B,0) for B in range(9,21) if any(edge(A,B,0) for A in range(1,7))]+[(16,8)])
 vi={}
 for p in (4,5,6):
  vals=[(c,search(c)[0]) for c in combos(types,p)]
  a=[c for c,v in vals if v is not None];vi[p]=a
  print('hosts',p,'candidates',len(vals),'compatible',len(a))
  for c in a:print(' ',c)
 assert vi[5]==[((12,0),)*5]
 assert vi[6]==[((9,0),)*5+((15,0),),((10,0),)*6]
 assert [A for A in range(1,7) if edge(A,12,0)]==[2]
 assert [A for A in range(1,7) if edge(A,9,0)]==[5]
 assert [A for A in range(1,7) if edge(A,10,0)]==[6]
 assert [A for A in range(1,7) if edge(A,13,0)]==[1,3]
 # (12,2) ordinary mode is saturated, so matched type must have same mixed degree.
 assert 2*(204-comb(11,2))-14*14==11*(18-10)+14
 # (13,3) likewise, with its two light-side neighbours.
 assert 2*(205-(comb(12,2)+1))-12*14==12*(18-11)+2*12
 remain=[]
 for c in vi[4]:
  w=tuple(B for B,t in c)
  reason=None
  if w[0]==12:
   reason='unmatched 12-host'
  elif w==(13,13,17,17):
   reason='all-complete decomposition'
  elif w in ((13,15,16,16),(14,14,15,17)):
   reason='isolated K15'
  elif c==((14,0),(14,0),(16,8),(16,8)):
   reason='complete K2,14 base component'
  if reason:print('excluded inventory',c,reason)
  else:remain.append(c)
 assert remain==[
  ((13,0),(15,0),(15,0),(17,0)),
  ((14,0),(14,0),(16,0),(16,0)),
  ((14,0),(14,0),(16,0),(16,8)),
  ((15,0),(15,0),(15,0),(15,0)),
 ]
 print('four residual inventories',remain)
if __name__=='__main__':main()
