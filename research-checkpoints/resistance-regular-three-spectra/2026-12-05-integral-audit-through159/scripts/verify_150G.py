"""Conditional 150G basis pruning, exact certificates."""
from certify_frames import *
case='150G';r=4
target=next(i for row in map(json.loads,open('REPLAY_150G.jsonl')) if isinstance(row,list) for i,k,c in [row] if k=='OPEN')
base=data(case,open('GRAM_150G.in').read().splitlines()[target]);G,D,V,W=base
A=[[(-1)**(i+j)*det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
U=[tuple(ip(v,a) for a in A) for v in V]
def compat(i,j):
 p=ip(U[i],V[j]);bound=-12+5*(39-(21+W[i])-(21+W[j]))
 if p%(5*D)!=3*D or p<D*bound:return False
 if W[i] and W[j]:
  from itertools import combinations
  if any(abs(U[i][a]*U[j][b]-U[i][b]*U[j][a])>D*D for a,b in combinations(range(r),2)):return False
 return True
expected=set(range(r))|{i for i in range(r,len(V)) if all(compat(i,j) for j in range(r))}
live=set(expected);n=0;closed=False
for row in map(json.loads,open('GLOBAL_150G.jsonl')):
 assert not closed
 if row[0]=='BASIS':assert row[1]==target and set(row[2])==expected
 elif row[0]=='REMOVE':
  _,i,Q,c=row
  assert i>=r and len(Q)==len(set(Q)) and i in live and Q[:r+1]==[*range(r),i] and {j for j in live-set(range(r))-{i} if compat(i,j)}<=set(Q)
  assert verify(constraints(case,base,[*range(r),r],Q,{r:1}),c)
  live.remove(i);n+=1
 elif row[0]=='CLOSED':
  _,J,c=row;assert live<=set(J) and J[:r]==list(range(r)) and len(J)==len(set(J))
  assert verify(constraints(case,base,list(range(r)),J),c)
  closed=True
 else:raise AssertionError(row[0])
assert closed
print(n,'exact optional deletions and final contradiction')
