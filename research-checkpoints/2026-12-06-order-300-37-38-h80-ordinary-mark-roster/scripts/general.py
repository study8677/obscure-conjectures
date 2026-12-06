from math import comb
def masks(A,B,p,q,c):
 s=A-1;t=B-1;n=s+t
 Z=[[],[]];links=[]
 for par,m in ((p,s),(q,t)):
  side=[]
  for i in range(par):side.extend([(i,1),(i,-1)])
  for j in range(m-2*par):side.append((par+j,0))
  Z[len(links)]=side
  links.append(0)
 R=[[0]*n for i in range(n)]
 for d,part in ((0,Z[0]),(s,Z[1])):
  for i,(u,a) in enumerate(part):
   for j,(v,b) in enumerate(part):
    if i!=j and (u!=v or a*b>=0):R[d+i][d+j]=1
 for i in range(c):R[2*p+i][s+2*q+i]=R[s+2*q+i][2*p+i]=1
 return R
def go():
 from collections import Counter
 retain=[];C=Counter()
 for k in range(12,27,2):
  T=(956-k)//2
  for A in range(1,(40-k)//2+1):
   B=40-k-A
   if B>17:continue
   for p in range((A-1)//2+1 if A%2==0 and A<=24 else 1):
    for q in range((B-1)//2+1 if B%2==0 and B<=24 else 1):
     for c in range(min(A-1-2*p,B-1-2*q)+1):
      D=A+B-2;R=masks(A,B,p,q,c);th=sum(map(sum,R))//2
      if not th<=T<=th+23*k:C['triangle']+=1;continue
      if sum(max(0,28-k-sum(r))for r in R)+4*k>108:C['deficit']+=1;continue
      for r in range(max(0,956-24*k-2*th),min(23*k,k*D,T-th)+1):
       e=T-th-r;v,w=divmod(r,D)
       if 0<=e<=comb(k,2) and (D-w)*comb(v,2)+w*comb(v+1,2)<=15*comb(k,2)+4*e:
        retain.append((A,B,p,q,c,k));break
      else:C['wedge']+=1
 return retain,C
if __name__=='__main__':
 R,C=go()
 print(len(R),C)
 for r in R:print(*r)
