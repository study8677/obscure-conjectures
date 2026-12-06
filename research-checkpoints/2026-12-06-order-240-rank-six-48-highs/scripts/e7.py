from root_data import root_data,matvec,dot,low_dual
from fractions import Fraction as F
from math import lcm,comb
from itertools import combinations
import json,sys
A,scale,H,_=root_data(7);Y=low_dual(A,scale,H)
data=json.load(open(sys.argv[2]));seen=set()
for q in json.load(open(sys.argv[1])):
 R=q['roots'];n=q['n'];S=[matvec(A,v) for v in R]
 E=[{i for i,s in enumerate(S) if dot(r,s)==1} for r in R]
 masks=set()
 for y in Y:
  w=[dot(r,y) for r in R]
  if any(j not in (0,1) for j in w):continue
  M=frozenset(i for i,j in enumerate(w) if j)
  if M and len(M)<=27 and all(len(E[i]&M)<=19 for i in M):masks.add(M)
 M=sorted(masks,key=lambda m:tuple(sorted(m)));num=len(M)
 A1=[];B=[];labels=[]
 def row(v,b,tag):A1.append(v);B.append(b);labels.append(tag)
 for i in range(n):
   x=[int(i in m) for m in M];k=28-len(E[i]);row(x,k,('mixed upper',i));row([-v for v in x],-k,('mixed lower',i))
 for i,j in combinations(range(n),2):
   row([int(i in m and j in m) for m in M],(22 if i in E[j] else 20)-len(E[i]&E[j]),('common upper',i,j))
 for i in range(n):
   k=28-len(E[i]);e=sum(len(E[i]&E[j]) for j in E[i])//2
   T=291-k//2
   c=[len(E[i]&m) if i in m else 0 for m in M]
   row([-x for x in c],-max(T-e-comb(k,2),2*(T-e)-19*k),('triangle lower',i))
   row(c,T-e,('triangle upper',i))
   v=[19-min(19,x+min(k-1,27-len(m)))-x if i in m else 0 for x,m in zip(c,M)]
   row(v,34-2*k-sum(22-len(E[i]&E[j]) for j in E[i]),('projector deficit',i))
 name=str((n,q['orbit']))
 w=data[name]
 assert len(w)==len(B) and all(type(x) is int and x>=0 for x in w)
 assert dot(B,w)<0 and all(dot(col,w)>=0 for col in zip(*A1))
 print(n,q['orbit'],num,'exact separator',dot(B,w))
 seen.add(name)
assert len(seen)==7 and seen==data.keys()
