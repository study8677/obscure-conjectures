from math import comb
from collections import Counter
res=[];cnt=Counter()
for k in range(0,21,2):
 for A in range(1,(42-k)//2+1):
  B=42-k-A
  if B>35:continue
  for p in range(1+(A-1)//2 if A<=20 and A%2==0 else 1):
   for q in range(1+(B-1)//2 if B<=20 and B%2==0 else 1):
    if p and q:continue
    for c in range(1+min(A-1-2*p,B-1-2*q) if not (p or q) else 1):
     th=comb(A-1,2)+comb(B-1,2)-p-q+c
     T=622-k//2
     if T<th or T>th+30*k:cnt['triangle']+=1;continue
     co=[(A-3,2*p),(A-2,A-1-2*p-c),(A-1,c),(B-3,2*q),(B-2,B-1-2*q-c),(B-1,c)]
     budget=sum(m*max(0,33-r-k) for r,m in co)
     if budget+2*k>76:cnt['deficit']+=1;continue
     upper=sum(m*min(k,33-r) for r,m in co)
     if upper<max(2*(T-th)-30*k,T-th-comb(k,2)):cnt['slots']+=1;continue
     res.append((A,B,p,q,c,k))
if __name__=='__main__':
 print(cnt,len(res),Counter(r[-1] for r in res))
 import json;open('modes.json','w').write(json.dumps(res))
