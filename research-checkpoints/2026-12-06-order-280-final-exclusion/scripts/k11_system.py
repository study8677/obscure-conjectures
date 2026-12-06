from itertools import combinations_with_replacement
from math import comb
modes={}
for a,b in combinations_with_replacement(range(1,9),2):
 ok=[(s,e) for s in range(max(0,a+b-11), min(a,b)+1) for e in (0,1)
      if abs(12*e-12*s+a*b)<=abs((6-a)*(6-b))]
 modes[a,b]=ok
def gen(sh=(),k=1,L=88,P=0):
 if k==9:
  if L==0 and 154<=P<=165:yield sh,P
  return
 if P>165 or (P+7*L//2)<154:return
 for j in range(L//k+1):
  if j>1 and not modes[k,k]:continue
  if j and any(q and not modes[r,k] for r,q in enumerate(sh,1)):continue
  yield from gen(sh+(j,),k+1,L-j*k,P+comb(k,2)*j)
def check(m,P):
 terms=[(a,b,s,e) for a,b in combinations_with_replacement(range(1,9),2) if (m[a-1]*m[b-1] if a!=b else comb(m[a-1],2)) for s,e in modes[a,b]]
 x=[];y=[];A=[];B=[]
 for a,b in combinations_with_replacement(range(1,9),2):
  q=m[a-1]*m[b-1] if a!=b else comb(m[a-1],2)
  if q:x.append([int(j==a and k==b) for j,k,s,e in terms]);y.append(q)
 x.append([s for _,_,s,_ in terms]);y.append(308)
 x.append([s*e for _,_,s,e in terms]);y.append(550-2*P)
 def lowc(P): q,r=divmod(P,55);return (55-r)*comb(q,2)+r*comb(q+1,2)
 u=[comb(s,2) for _,_,s,_ in terms]
 A.extend([u,[-v for v in u]]);B.extend([P,-lowc(P)])
 for t in range(1,9):
  if not m[t-1]:continue
  A.append([e*(int(a==t)+int(b==t)) for a,b,s,e in terms]);B.append(m[t-1]*(17-t))
  A.append([s*e*(int(a==t)+int(b==t)) for a,b,s,e in terms]);B.append(m[t-1]*t*(10-t))
 return terms,x,y,A,B
