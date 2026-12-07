from itertools import combinations
from collections import Counter,defaultdict
from fractions import Fraction as F
U=(1<<7)-1
E=[sum(1<<i for i in z) for z in combinations(range(7),2)]
T=[sum(1<<i for i in z) for z in combinations(range(7),3)]
compat=[sum(1<<j for j,y in enumerate(T) if x&y) for x in T]
shadow=[sum(1<<j for j,e in enumerate(E) if x&e==e) for x in T]
A=[sum(1<<y for y in range(128) if (x^y).bit_count()==2)for x in range(128)]
counts=Counter(); upper=0; freq=Counter()
raw=Counter();ranked=defaultdict(Counter); deg10=defaultdict(Counter)
def rank(R):
 rows=[[F(1),*(F((-1)**(x>>j&1)) for j in range(7))] for x in R]
 n=0
 for c in range(8):
  i=next((i for i in range(n,len(rows))if rows[i][c]),None)
  if i is None:continue
  rows[n],rows[i]=rows[i],rows[n]
  for i in range(n+1,len(rows)):
   q=rows[i][c]/rows[n][c]
   if q: rows[i]=[u-q*v for u,v in zip(rows[i],rows[n],strict=True)]
  n+=1
 return n
def scan(mask, selected, sh):
 global upper
 k=len(selected);counts[k]+=1
 up=22+k-sh.bit_count()
 upper=max(upper,up);freq[up]+=1
 if up>=16:
  avail=[e for j,e in enumerate(E)if not sh>>j&1]
  B=[0,*[U^T[j]for j in selected],*avail]
  Bmask=sum(1<<x for x in B)
  for m in range(16,up+1):
   for omit in combinations(avail,up-m):
    raw[m]+=1
    X=Bmask^sum(1<<e for e in omit)
    if any((d:=(X&A[x]).bit_count())<6 or d%2 for x in B if X>>x&1):continue
    R=[x for x in B if X>>x&1]
    r=rank(R)
    ranked[m][r]+=1
    if r==8:
     deg10[m][sum((X&A[x]).bit_count()>=10 for x in R)]+=1
 while mask:
  u=mask&-mask; j=u.bit_length()-1;mask^=u
  scan(mask&compat[j],(*selected,j),sh|shadow[j])
scan((1<<35)-1,(),0)
print(sorted(counts.items()),sum(counts.values()))
print(upper,sorted(freq.items()))
print(raw,dict(ranked),dict(deg10))
assert sum(counts.values())==1278686 and upper==22
assert raw=={16:7914655,17:1909593,18:348705,19:49210,20:5495,21:462,22:22}
assert ranked=={16:{8:23520,7:22946,6:21},17:{7:1785},18:{7:630},21:{7:21}}
assert deg10=={16:{7:10080,6:5040,4:5040,2:3360}}
