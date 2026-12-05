"""Exact aggregate necessary conditions viewed from one prescribed vertex.
Every orientation of an edge between states is counted; diagonal arcs count
twice. The anchor is an explicit singleton state in every run.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from certify_frames import find,verify
import json,sys

def system(anchor,num_fixed):
 n=[21,166];q=[4,6];d=[14,15];offset=1;S=135;x=2
 states=[(anchor,q[anchor],0)]
 for w in (0,1):
  hi= min(q[anchor],q[w]) if w==anchor else 4
  for t in range(-1,hi+1):
   for a in (0,1):
    if a and t==-1 and (w or anchor):continue
    states.append((w,t,a))
 K=len(states)
 pair=list(combinations_with_replacement(range(K),2))
 I={ij:K+i for i,ij in enumerate(pair)}
 E=[];U=[]
 def push(rows,l,b=0):rows.append(({i:x for i,x in l.items() if x},b))
 def pop(cond):
  return {i:1 for i,s in enumerate(states) if cond(i,s)}
 for w in (0,1):
  push(E,pop(lambda i,s:s[0]==w),n[w])
 push(E,{0:1},1)
 push(E,pop(lambda i,s:s[0]==anchor and s[1]==q[anchor]),num_fixed)
 push(E,{i:t for i,(w,t,a) in enumerate(states)},0)
 push(E,{i:t*t for i,(w,t,a) in enumerate(states)},S*q[anchor])

 for i,(w,t,a) in enumerate(states):
  ids=[I[min(i,j),max(i,j)] for j in range(K)]
  push(E,{**dict.fromkeys(ids,1),i:-d[w]})
  push(E,{**{z:t2 for z,(w2,t2,a2) in zip(ids,states)},i:-(d[w]-x)*t})
  common=d[anchor] if i==0 else t+1+(anchor+w)*a
  push(E,{**{z:a2 for z,(w2,t2,a2) in zip(ids,states)},i:-common})
  if i:
   # Actual designated anchor-adjacency in each state.
   push(E,{ids[0]:1,i:-a})
  else:push(E,{ids[0]:1})
  if w==1:
   low={z:-1 for z,(w2,t2,a2) in zip(ids,states) if w2==0}
   push(U,{**low,i:1})
   push(U,{**{z:-v for z,v in low.items()},i:-5})
  # If anchor is high, its negative-dot high and mixed groups have
  # no common neighbors with it, and A^2 constraints encode this.
 # Sum degree and center are explicit; all variables nonnegative.
 return E,U,K+len(pair)

def run(mode,file):
 records=iter(map(json.loads,open(file))) if mode=='verify' else None
 for w in (0,1):
  for m in range((1,4)[w],(21,22)[w]+1):
   S=system(w,m)
   if records is None:
    c=find(S);print(json.dumps([w,m,c],separators=(',',':')),flush=True)
   else:
    a,k,c=next(records);assert (a,k)==(w,m)
    if c is not None:assert verify(S,c)
 if records is not None:assert next(records,None) is None
if __name__=='__main__':run(*sys.argv[1:])
