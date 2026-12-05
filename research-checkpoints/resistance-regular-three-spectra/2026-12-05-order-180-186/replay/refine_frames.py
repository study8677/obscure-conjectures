"""Maximal compatible supports and exact conditional neighborhood pruning."""
from certify_frames import *
from itertools import combinations
from sys import argv
case=argv[1];Gfile=argv[2];first=argv[3]
r=CASES[case][0]
manifest160=json.load(open("CASES_160.json")) if case.startswith("160_") else {}
requests={int(x[0]) for x in map(json.loads,open(first)) if isinstance(x,list) and x[1]=='OPEN'}
cnt=Counter()
def maximal(P,N):
 # Bron--Kerbosch with pivot; deterministic integer labels.
 def go(R,P,X):
  if not P and not X:
   yield R
   return
  p=max(P|X,key=lambda i:(len(N[i]&P),-i))
  for i in sorted(P-N[p]):
   yield from go((*R,i),P&N[i],X&N[i])
   P.remove(i)
   X.add(i)
 return go((),set(P),set())
def systems(base,C):
 G,D,V,W=base
 start=list(range(r))
 state=[*start,*C]
 while True:
  possible=constraints(case,base,start,state)
  if (c:=find(possible)) is not None:
   yield ["CLOSED",state,c]
   return
  remove=[]
  for i in range(r,len(state)):
   cond=constraints(case,base,[*start,i],state,{i:CASES[case][-1] if W[state[i]] else 1})
   if (c:=find(cond)) is not None:
    yield ["REMOVE",state,i,c]
    remove.append(i)
  if not remove:
   yield ["OPEN",state]
   return
  drop=set(remove)
  state=[x for i,x in enumerate(state) if i not in drop]
for idx,line in enumerate(open(Gfile)):
 if idx not in requests:continue
 G,D,V,W=base=data(case,line)
 A=[[(-1)**(i+j)*det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
 u=[tuple(ip(v,row) for row in A) for v in V]
 def ok(i,j):
  p=ip(u[i],V[j])
  _,n,d,e,x,y,z,lo,hi,S,F,mh=CASES[case]
  off=F*y*z//n
  if case in ("147V","147W"):lb=-2 if W[i] or W[j] else -3
  else:
   lb=F*min(0,y+z-((e if W[i] else d)+(e if W[j] else d)))-off
  if case.startswith("160_"):lb=manifest160[case][11][W[i]][W[j]]
  if p%(D*F)!=((-off)%F)*D or p<D*lb:return False
  if case in ("147V","154B") or ((case in ("147W","148A","153A","154A") or case.startswith("150")) and W[i] and W[j]):
   if any(abs(u[i][a]*u[j][b]-u[i][b]*u[j][a])>D*D for a,b in combinations(range(r),2)):return False
  return True
 P={i for i in range(r,len(V)) if all(ok(i,j) for j in range(r))}
 N={i:{j for j in P if i!=j and ok(i,j)} for i in P}
 print(json.dumps(["BASIS",idx]),flush=True)
 for C in maximal(P,N):
  F=[W[i] for i in (*range(r),*C)]
  if not min(F)==0 or not max(F)==1:continue
  print(json.dumps(["CLIQUE",C]),flush=True)
  for event in systems(base,C):
   print(json.dumps(event),flush=True);cnt[event[0]]+=1
print(json.dumps(cnt),flush=True)
