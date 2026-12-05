"""Exact frame populations and forced adjacency for the first basis."""
import json,sys
from fractions import Fraction as F
from itertools import combinations
import certify_frames as cf
key='207_56_58_2'
cf.CASES[key]=(2,207,56,58,9,46,60,28,179,5661,3,1)
rows=list(sys.stdin);assert len(rows)==2
B=cf.data(key,rows[1])
tail=[json.loads(s) for s in open(sys.argv[1])]
assert len(tail)==1 and tail[0][:2]==[1,'N']
assert cf.verify(cf.constraints(key,B,(0,1)),tail[0][2])
G,D,V,W=base=cf.data(key,rows[0]);r=2;K=len(V)
Adj=[[G[1][1],-G[0][1]],[-G[1][0],G[0][0]]]
assert cf.det(G)==D
pairs=[[cf.ip([cf.ip(v,a) for a in Adj],w) for w in V] for v in V]
def pair(i,j):
    a=pairs[i][j]
    return a%D==0 and (a//D+40)%3==0 and a>=-(58+6*(W[i]+W[j]))*D
cliques=[]
for bits in range(1<<(K-r)):
    T={i+r for i in range(K-r) if bits>>i&1}
    if any(not pair(i,j) for i,j in combinations(T,2)):continue
    if any(all(pair(i,j) for j in T) for i in set(range(r,K))-T):continue
    cliques.append(sorted(T))
assert cliques==[[3,4,7,8,9],[2,5,6,9,10]]
def unique(M):
    M=[list(map(F,row)) for row in M];n=len(M[0])-1;i=0;p=[]
    for j in range(n):
       k=next((k for k in range(i,len(M)) if M[k][j]),None)
       if k is None:continue
       M[i],M[k]=M[k],M[i]
       h=M[i][j];M[i]=[x/h for x in M[i]]
       for k in range(len(M)):
         if k!=i:
            h=M[k][j];M[k]=[x-h*y for x,y in zip(M[k],M[i])]
       p.append(j);i+=1
    if any(all(x==0 for x in row[:-1]) and row[-1] for row in M):
       return None
    assert p==list(range(n))
    return [row[-1] for row in M[:n]]
for c in cliques:
    state=list(range(r))+c
    E,U,n=cf.constraints(key,base,(),state=state)
    M=[[a.get(j,0) for j in range(n)]+[b] for a,b in E]
    sols=[]
    for t in range(180):
       a=unique(M+[[int(j==n-1) for j in range(n)]+[t]])
       if a is not None and all(v>=0 and v.denominator==1 for v in a):
          actual=[int(v)+int(j<r) for j,v in enumerate(a)]
          sols.append(actual)
    assert len(sols)==1
    m=sols[0]
    target=[(i,j) for s,i in enumerate(state) for t,j in enumerate(state)
            if W[i] and W[j] and m[s]==58 and m[t]>=2 and pairs[i][j] < -40*D]
    assert len(target)==1
    for i,j in target:
        assert (pairs[j][j]//D+40)//3 == 34 < 58
    print('exact permissible population:',list(zip(state,m)))
print("both compatibility cases excluded")
