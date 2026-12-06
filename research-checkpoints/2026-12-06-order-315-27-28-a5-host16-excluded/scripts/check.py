from fractions import Fraction as F
J,p=16,8
k=30-J
B=2*k
assert (B,p)==(28,8)
assert 19-(J-4)==7
assert 2+F(B,4)==30-21
j=J-p+1;diag=F(j,4)+F(1,38)
possible={e:tuple(d for d in range(p+1) if abs(F(e)-diag+F(d,2))<=3-diag)for e in (0,1)}
assert possible=={0:(4,5,6),1:(2,3,4)}
print(f'half-lows {B}; sign length {p}; allowed distances {possible}')
partial=[]
for a in range(B):
 for b in range(B):
  if 2*a+b!=2*p:continue
  for d in range(B):
   for e in range(B):
    if 4*a+2*b-2*d-4*e!=-p:continue
    if 16*a+4*b+4*d+16*e!=B*p-p*p:continue
    c=B-1-a-b-d-e
    partial.append((a,b,c,d,e))
assert partial==[(0,16,-7,16,2),(1,14,-7,18,1),(2,12,-7,20,0)]
print(f'moment tuples {partial}; none nonnegative')
print('host weight 16, eight opposite pairs: excluded')
