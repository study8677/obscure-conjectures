import ast
from cut1974_struct import exclusion
from math import comb
from itertools import combinations_with_replacement
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import numpy as np,json
import cut_lattice_edges_filter as base

def matrix(a,b):
 C=base.C
 E=sum(n*(k-16)*(k-18)for k,n in a)+sum(n*(h-11)*(h-13)for h,n in b)
 M=58*C-59732+E
 T=52*M-735*C+6*122*172
 e4=T-54*M+729*C; assert e4%4==0
 z7=376156-189*C-7*E
 G=[(1,k,n,(k-16)//2)for k,n in a]+[(0,k,n,(11-k)//2)for k,n in b]
 p=len(G); pairs=list(combinations_with_replacement(range(p),2)); J=len(pairs); W=J+p
 def row(dic):
  v=[0]*W
  for i,x in dic.items():v[i]=x
  return v
 def inc(pair,i):
  return int(pair[0]==i)+int(pair[1]==i)
 def opp(pair,i):
  return pair[1] if pair[0]==i else pair[0]
 rows=[];rhs=[]
 def add(v,s):rows.append(v);rhs.append(s)
 for i,(H,k,n,z) in enumerate(G):
  for targ in (0,1):
   d=(26-k if targ else k)if H else (k if targ else 25-k)
   add(row({j:inc(pair,i)for j,pair in enumerate(pairs)if inc(pair,i) and G[opp(pair,i)][0]==targ}),n*d)
 add(row({j:G[i][3]*G[k][3]for j,(i,k)in enumerate(pairs)}),(sum(n*(25+H)*z*z for H,k,n,z in G)-e4//4)//2)
 eq=len(rows)
 for j,(i,k)in enumerate(pairs):
  n=G[i][2];m=G[k][2]
  add(row({j:1}),comb(n,2)if i==k else n*m)
 ranges=base.make_intervals(a,b,True)+base.make_intervals(b,a,False)
 for i,(H,k,m,z)in enumerate(G):
  check,lo,hi=ranges[i]
  assert check==m
  coef={j:inc(pair,i)*G[opp(pair,i)][1]*(1-2*G[opp(pair,i)][0]) for j,pair in enumerate(pairs)if inc(pair,i)}
  bias=m*(49-5*k if H else -35+6*k)
  for l in range(lo//m,hi//m+1):
   d=(14*l+22)**2-(14*l+8)**2
   v={j:val*d for j,val in coef.items()};v[J+i]=-2
   add(row(v),-2*m*(14*l+8)**2-(bias-m-2*m*l)*d)
 add(row({J+i:1 for i in range(p)}),882*z7)
 return rows,rhs,eq,2*p,J,p
if __name__=='__main__':
 import sys
 fn=f'cut{base.C}_fast.raw'
 shards,shard=map(int,sys.argv[2:4])
 ii=0
 for line in open(fn):
  if not line.startswith('('):continue
  if ii%shards!=shard: ii+=1;continue
  a,b,_,_=ast.literal_eval(line)
  if exclusion(a,b): ii+=1;continue
  A,bv,E,degree,J,p=matrix(a,b)
  C=np.array(A,dtype=np.int64);b0=np.array(bv,dtype=np.int64)
  f=linprog(b0,A_ub=csr_matrix(-C.T),b_ub=[0]*C.shape[1],bounds=[(-1,1)]*E+[(0,1)]*(len(b0)-E))
  print(ii,f.success,f.fun,flush=True)
  if f.success and f.fun<-1e-6:
   for fac in (100,1000,10000,100000,1000000,10000000,100000000):
    y=np.rint(f.x*fac).astype(np.int64); y[E:]=np.maximum(y[E:],0)
    chk=y@C
    y[:degree]+=max(0,int(max((-chk[:J]+1)//2)))
    y[-1]+=max(0,int(max(-chk[J:])))
    if min(y@C)>=0 and y@b0<0:
     print(json.dumps([ii,[[j,int(v)] for j,v in enumerate(y)if v]],separators=(',',':')),flush=True);break
   else:print('FAIL ROUND',ii)
  ii+=1
