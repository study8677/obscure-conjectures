from fractions import Fraction as F
from math import isqrt
from itertools import product
import sys
while h:=sys.stdin.readline():
 r,sc,n=map(int,h.split())
 H=[list(map(int,sys.stdin.readline().split())) for _ in range(r)]
 V=[tuple(map(int,sys.stdin.readline().split())) for _ in range(n)]
 A=[[2*(i==j) for j in range(r)] for i in range(r)]
 for i in range(r-2):A[i][i+1]=A[i+1][i]=-1
 A[2][r-1]=A[r-1][2]=-1
 def norm(k):return F(sum(a*sum(b*c for b,c in zip(u,k)) for a,u in zip(k,H)),sc)
 todo=[k for k in product(*(range(isqrt(3*sc//H[i][i])+1) for i in range(r))) if 0<norm(k)<=3]; seen=set(todo)
 while todo:
  v=todo.pop()
  for i in range(r):
   w=tuple(x-v[i]*y for x,y in zip(v,A[i]))
   if w not in seen:seen.add(w);todo.append(w)
 print(r,len(seen))
 for k in sorted(seen):
  z=norm(k)
  m=216 if z<=1 else int(F(2)/(z-1))
  print(m,*k)
