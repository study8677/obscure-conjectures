from math import comb
R=[]
for k in range(0,15,2):
 D=28-k;T=222-k//2
 for a in range(1,21):
  b=30-k-a
  if not a<=b<=20:continue
  for c in range(a):
   h=comb(a-1,2)+comb(b-1,2)+c
   if not h<=T<=h+13*k:continue
   d=(a-1-c)*max(0,18-k-(a-2))+(b-1-c)*max(0,18-k-(b-2))
   d+=c*max(0,18-k-(a-1))+c*max(0,18-k-(b-1))
   if d+4*k>60:continue
   for r in range(max(0,444-14*k-2*h),min(13*k,k*D,T-h)+1):
    e=T-h-r;v,w=divmod(r,D)
    if 0<=e<=comb(k,2) and (D-w)*comb(v,2)+w*comb(v+1,2)<=5*comb(k,2)+4*e:
     R.append((a,b,c,k));break
assert len(R)==54
assert all(a<=6 and b>=12 for a,b,c,k in R)
S=[r for r in R if r[2]==0]
assert all(a<=5 and 14<=b<=20 for a,b,c,k in S)
assert (24+19)//20==2 and 24//14==1
assert (192+19)//20==10>1+7
for r in S:print(*r)
print("24 highs: no possible host count; 192 highs: need at least 10 directions, budget 8.")
