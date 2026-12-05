from math import comb
modes=[]
for k in (0,2,4,6):
 m=16-k;T=73-k//2
 assert m>8
 for a in range(1,(m+2)//2+1):
  b=m+2-a
  if b>12 or comb(a-1,2)+comb(b-1,2)+a-1<T-7*k:continue
  if (a-1)*max(0,10-k-(a-1))>14-2*k:continue
  if a==1 and T-comb(m,2)>m*max(0,10-(b-2))+comb(k,2):continue
  modes.append((k,a,b))
assert modes==[(4,2,12),(6,1,11)]
print("ordinary types",modes)
assert 4+comb(4,2)<71-(comb(11,2)+1)
print("(2,12): at most 10 mixed triangles, needs at least 15")
assert 70-comb(10,2)==10+comb(6,2)==25
assert 15//6==2 and 6*(15//6-1)<10
print("(1,11): equality forces disjoint low neighbor sets, codegree contribution at most 6 rather than 10")
