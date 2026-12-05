from fractions import Fraction as F
from math import isqrt
from itertools import product
import sys
M=F(48,7)
f=sys.stdin
while h:=f.readline():
 d,s,n=map(int,h.split())
 H=[list(map(int,f.readline().split())) for _ in range(d)]
 V=[list(map(int,f.readline().split())) for _ in range(n)]
 if d<7:continue
 def ip(a,b):return sum(x*y for x,y in zip(a,b))
 def norm(k):return ip(k,[ip(k,u) for u in H])
 C=[[2*(a==b) for a in range(d)] for b in range(d)]
 for j in range(d-2):C[j][j+1]=C[j+1][j]=-1
 C[2][d-1]=C[d-1][2]=-1
 dom=[k for k in product(*(range(1+isqrt(int(M*s)//H[i][i])) for i in range(d))) if 0<norm(k)<=M*s]
 D=set(dom);Q=dom[:]
 for k in Q:
  for i in range(d):
   w=tuple(x-k[i]*y for x,y in zip(k,C[i]))
   if w not in D:D.add(w);Q.append(w)
 Q=[k for k in Q if any(ip(k,row)%s for row in H)]
 print(d,s,len(Q))
 for k in sorted(Q):print(norm(k),*k)
