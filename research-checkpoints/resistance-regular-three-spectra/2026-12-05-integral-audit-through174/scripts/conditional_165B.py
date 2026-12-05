"""Exact deletion with a tie break among eligible (at least four high) bases."""
from certify_frames import *
from itertools import combinations, permutations
from sys import argv
case='165B'
r=5
idx=int(argv[1]);path=argv[2]
base=data(case,open(path).read().splitlines()[idx]);G,D,V,W=base
seq=[(0,j) for j in range(1,r)]+[(i,j) for j in range(2,r) for i in range(1,j)]
orders={tuple(T):[p for p in permutations(range(r)) if [T[i] for i in p]==sorted(T)]
        for T in ([1]*5,*([0 if i==s else 1 for i in range(r)] for s in range(r)))}
def key(A,T):
 return (r-sum(T),min(tuple(A[p[i]][p[j]] for i,j in seq) for p in orders[tuple(T)]))
basiskey=key(G,W[:r])
A=[[(-1)**(i+j)*det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
U=[tuple(ip(v,a) for a in A) for v in V]
def new_basis(P,p=0):
 H=[row[:] for row in G];T=W[:r].copy()
 for i,j in P:
  for k in range(r):H[i][k]=H[k][i]=V[j][k]
  H[i][i]=8 if W[j] else 5
  T[i]=W[j]
 if len(P)==2:
  i,j=P[0][0],P[1][0];H[i][j]=H[j][i]=p
 return H,T
def allowed(P):
 return sum(W[:r])+sum(W[j]-W[i] for i,j in P)>=4
def tok(j):
 for i in range(r):
  P=((i,j),)
  if allowed(P) and abs(U[j][i])==D and key(*new_basis(P))<basiskey:return False
 return True
def pair(i,j):
 p=ip(U[i],V[j]);lb=-2 if W[i] or W[j] else -3
 if p%D or p<D*lb:return False
 for a,b in combinations(range(r),2):
  R=((a,i),(b,j))
  if not allowed(R):continue
  z=abs(U[i][a]*U[j][b]-U[i][b]*U[j][a])
  if z>D*D or (z==D*D and key(*new_basis(R,p//D))<basiskey):return False
 return True
initial=[*range(r),*(j for j in range(r,len(V)) if tok(j) and all(pair(j,k) for k in range(r)))]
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
 if len(argv)>3:replay(argv[3])
 else:run()
