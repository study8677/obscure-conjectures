"""Maximum-volume tie break + conditional exact row deletion for 160 rank four."""
from certify_frames import *
from itertools import combinations,permutations
from sys import argv
case='160_25_26_4'
idx=int(argv[1]);r=CASES[case][0]
base=data(case,open(f'GRAM_{case}.in').read().splitlines()[idx])
G,D,V,W=base
assert r==4 and all(W[j] for j in range(r))
perm=list(permutations(range(r)))
pairs=[(0,j) for j in range(1,r)]+[(i,j) for j in range(2,r) for i in range(1,j)]
def key(A):
 return min(tuple(A[p[i]][p[j]] for i,j in pairs) for p in perm)
basekey=key(G)
A=[[(-1)**(i+j)*det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
U=[tuple(ip(v,a) for a in A) for v in V]
def rep(P,p=0):
 H=[row[:] for row in G]
 for i,j in P:
  for k in range(r):H[i][k]=H[k][i]=V[j][k]
  H[i][i]=21
 if len(P)==2:
  i,j=P[0][0],P[1][0];H[i][j]=H[j][i]=p
 return H
def tp(j):
 return not W[j] or all(abs(U[j][i])!=D or key(rep(((i,j),)))>=basekey for i in range(r))
def pair(i,j):
 p=ip(U[i],V[j]);lb=-11-2*(W[i]+W[j])
 if p%(2*D)!=D or p<D*lb:return False
 if W[i] and W[j]:
  for a,b in combinations(range(r),2):
   z=abs(U[i][a]*U[j][b]-U[i][b]*U[j][a])
   if z>D*D or (z==D*D and key(rep(((a,i),(b,j)),p//D))<basekey):return False
 return True
initial=[*range(r),*(j for j in range(r,len(V)) if tp(j) and all(pair(j,k) for k in range(r)))]
def run():
 state=initial
 print(json.dumps(["BASIS",idx,len(V),state]),flush=True)
 N={i:{j for j in state[r:] if i!=j and pair(i,j)} for i in state[r:]}
 while True:
  if (c:=find(constraints(case,base,list(range(r)),state))) is not None:
   print(json.dumps(["CLOSED",state,c]),flush=True);return
  drop=set()
  for i in state[r:]:
   Q=[*range(r),i,*(j for j in state[r:] if j in N[i] and j not in drop)]
   if (c:=find(constraints(case,base,[*range(r),r],Q,{r:1}))) is not None:
    print(json.dumps(["REMOVE",i,Q,c]),flush=True);drop.add(i)
  if not drop:
   print(json.dumps(["OPEN",state]),flush=True);return
  state=[j for j in state if j not in drop]
def replay(path):
 alive=set(initial);done=False;n=0
 for s in map(json.loads,open(path)):
  assert not done
  t=s[0]
  if t=="BASIS":
   assert s[1]==idx and s[2]==len(V) and set(s[3])==alive
  elif t=="REMOVE":
   i,Q,c=s[1:]
   assert i>=r and len(Q)==len(set(Q)) and i in alive and Q[:r+1]==[*range(r),i]
   assert {j for j in alive-set(range(r))-{i} if pair(i,j)}<=set(Q)
   assert verify(constraints(case,base,[*range(r),r],Q,{r:1}),c)
   alive.remove(i);n+=1
  elif t=="CLOSED":
   Q,c=s[1:];assert alive<=set(Q) and Q[:r]==list(range(r)) and len(Q)==len(set(Q))
   assert verify(constraints(case,base,list(range(r)),Q),c);done=True
  elif t=="OPEN":
   assert set(s[1])==alive
  else:raise AssertionError(t)
 assert done
 print(n,'conditional deletions;', 'closed' if done else 'open')
if __name__=='__main__':
 if len(argv)>2:replay(argv[2])
 else:run()
