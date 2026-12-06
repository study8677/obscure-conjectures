from fractions import Fraction as F
modes=[(12,4),(12,5),(12,6),(14,6),(14,7)]
left=[]
for J,p in modes:
 for z in range(-p,p+1,2):
  for e in (0,1):
   assert e*z <= F(z*z+4*z+(3 if p%2 else 4),8)
   if p%2==0: assert e*z <= F(z*z,4)+F(z,2)
   if p==4 and abs(z)==4:assert e*z<=F(z*z,4)+F(z,2)-2
 for s in range(16-J+1):
  B=2*(30-J-s)
  assert B>=28
  assert 2*(2*(23-J-s)-B//2)==B-28
  low=p*(27*B-644)
  second=p*B*B+p*(p-1)*(B-28)**2-B*p*p
  upper=F(second-4*B*p+(3 if p%2 else 4)*B*(B-1),8)
  if p%2==0:
   u=F(second,4)-F(B*p,2)
   if p==4:
    a,b=divmod(B,8)
    duplicates=b*(a+1)*a+(8-b)*a*(a-1)
    u-=2*duplicates
   upper=min(upper,u)
  state='excluded' if low>upper else 'open'
  print(f'host {J}, pairs {p}, half-lows {B}: required {low}; upper {upper}; {state}')
  if state=='open':left.append((J,p,B))
assert left==[(12,4,28),(12,5,28),(12,6,28),(14,6,28)]
