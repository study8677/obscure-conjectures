from math import comb
from collections import Counter
res=[];cnt=Counter()
for k in (1,3,5):
 for A in range(1,(21-k)//2+1):
  B=21-k-A
  if B>15:continue
  for p in range(1+(A-1)//2 if A<=12 and not A%2 else 1):
   for q in range(1+(B-1)//2 if B<=12 and not B%2 else 1):
    if p and q:continue
    for c in range(1+min(A-1-2*p,B-1-2*q) if not (p or q) else 1):
     th=comb(A-1,2)+comb(B-1,2)-p-q+c
     T=(227-k)//2
     if T<th or T>th+10*k:cnt['triangle']+=1;continue
     co=[(A-3,2*p),(A-2,A-1-2*p-c),(A-1,c),(B-3,2*q),(B-2,B-1-2*q-c),(B-1,c)]
     budget=sum(m*max(0,13-r-k) for r,m in co)
     if budget+2*k>20:cnt['deficit']+=1;continue
     upper=sum(m*min(k,13-r) for r,m in co)
     if upper<max(2*(T-th)-10*k,T-th-comb(k,2)):cnt['slots']+=1;continue
     res.append((A,B,p,q,c,k))
if __name__=='__main__':
 print("ordinary survivors:",len(res),"coarse rejects:",sum(cnt.values()));assert not res
