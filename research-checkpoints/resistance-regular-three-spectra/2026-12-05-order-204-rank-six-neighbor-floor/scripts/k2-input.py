"""Exact finite root-slice and arithmetic checks for the rank-seven exclusion."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, isqrt, lcm, ceil
import json
import sys

def inverse(A):
    n=len(A)
    M=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    det=F(1)
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i])
        if j!=i:M[i],M[j]=M[j],M[i];det=-det
        p=M[i][i];det*=p
        M[i]=[v/p for v in M[i]]
        for k in range(n):
            if k!=i and M[k][i]:
                c=M[k][i]
                M[k]=[x-c*y for x,y in zip(M[k],M[i])]
    return det,[row[n:] for row in M]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def matvec(A,b):
    return tuple(dot(v,b) for v in A)

def root_data(r):
    A=[[2*int(i==j) for j in range(r)] for i in range(r)]
    for i,j in [(k,k+1) for k in range(r-2)]+[(2,r-1)]:
        A[i][j]=A[j][i]=-1
    det,Inv=inverse(A)
    assert det=={6:3,7:2,8:1}[r]
    scale=lcm(*(x.denominator for row in Inv for x in row))
    H=[[int(x*scale) for x in row] for row in Inv]
    assert all(x>0 for row in H for x in row)
    R={tuple(int(i==j) for j in range(r)) for i in range(r)}
    pending=list(R)
    while pending:
        alpha=pending.pop()
        for i,a in enumerate(matvec(A,alpha)):
            beta=tuple(x-int(i==j)*a for j,x in enumerate(alpha))
            if beta not in R:
                R.add(beta)
                pending.append(beta)
    assert len(R)=={6:72,7:126,8:240}[r]
    assert all(dot(x,matvec(A,x))==2 for x in R)
    return A,scale,H,sorted(R)

def records(r):
    A,scale,H,R=root_data(r)
    ranges=[range(1+isqrt(17*scale//2//H[i][i])) for i in range(r)]
    for k in product(*ranges):
        z=matvec(H,k)
        norm=F(dot(k,z),scale)
        if not 0<norm<=F(17,2):continue
        slice_=[a for a in R if dot(a,k)==1]
        max_degree=max((sum(dot(a,matvec(A,b))==1 for b in slice_) for a in slice_),default=0)
        cap=len(slice_)
        if r==8 and norm==2:
            assert all(v%scale==0 for v in z)
            t=tuple(v//scale for v in z)
            root_set=set(slice_)
            for a in slice_:
                b=tuple(y-x for x,y in zip(a,t))
                assert b!=a and b in root_set and dot(a,matvec(A,b))==-1
            assert cap%2==0
            cap//=2
        yield {'type':f'E{r}','dominant_inner_products':k,
               'norm_squared':str(norm),'slice_size':len(slice_),
               'largest_slice_degree':max_degree,'component_size_bound':cap}



def low_dual(A,scale,H):
    r=len(A)
    ranges=[range(1+isqrt(3*scale//H[i][i])) for i in range(r)]
    starts=[k for k in product(*ranges) if F(dot(k,matvec(H,k)),scale)<=3]
    seen=set(starts);pending=list(starts)
    while pending:
        k=pending.pop()
        for j in range(r):
            b=tuple(x-k[j]*A[i][j] for i,x in enumerate(k))
            if b not in seen:
                seen.add(b);pending.append(b)
    data={}
    for k in seen:
        x=matvec(H,k);norm=F(dot(k,x),scale)
        assert norm<=3
        data[k]=(x,norm)
    return data

out=[]
for r in (6,7,8):
  A,sc,H,R=root_data(r)
  ii={a:matvec(A,a) for a in R}
  lows=low_dual(A,sc,H)
  for w in records(r):
    if w['largest_slice_degree']<20:continue
    k=w['dominant_inner_products']
    sl={a for a in R if dot(a,k)==1}
    todo=set(sl)
    while todo:
      a=min(todo);o={a};q=[a]
      while q:
        f=q.pop()
        for i in range(r):
          if k[i]:continue
          b=tuple(v-int(i==j)*ii[f][i] for j,v in enumerate(f))
          if b not in o:o.add(b);q.append(b)
      todo-=o
      N=sorted(b for b in sl if dot(a,ii[b])==1)
      if len(N)<20:continue
      adj=[sum(1<<j for j,y in enumerate(N) if dot(x,ii[y])==1) for x in N]
      bad=[sum(1<<j for j,y in enumerate(N) if dot(x,ii[y])<0) for x in N]
      lp=[]
      for v,(x,norm) in lows.items():
          if dot(v,a)!=1:continue
          pr=[dot(v,b) for b in N]
          allow=sum(1<<j for j,v in enumerate(pr) if v in (0,1))
          if allow.bit_count()<20:continue
          one=sum(1<<j for j,v in enumerate(pr) if v==1)
          lp.append((v,x,norm,allow,one))
      pairs=set()
      for i,(v,x,m,A0,X) in enumerate(lp):
       for u,y,n,B0,Y in lp[i:]:
          ok=A0&B0
          if ok.bit_count()<20:continue
          p=F(dot(v,y),sc)
          for delta in (0,1):
              if (delta-p)**2<=(3-m)*(3-n):
                 a0,b0=sorted([(A0,X),(B0,Y)]);pairs.add((a0,b0,delta))
      est=sum(comb((u[0]&v[0]).bit_count(),20) for u,v,_ in pairs)
      out.append((w['type'],w['norm_squared'],len(o),len(N),adj,bad,sorted(pairs),est))
print(len(out))
for t,n,o,k,adj,bad,pairs,est in out:
 if '--summary' in sys.argv:
   print(t,n,o,k,len(pairs),est)
   continue
 states=sorted({s for u,v,_ in pairs for s in (u,v)})
 ix={s:i for i,s in enumerate(states)}
 print(t,n,o,k,len(pairs),len(states))
 print(' '.join(map(str,adj)));print(' '.join(map(str,bad)))
 for s in states:print(*s)
 for u,v,d in pairs:print(ix[u],ix[v],d)
