from fractions import Fraction
def partitions(n,m=2):
    if n==0:yield ()
    for k in range(m,n+1):
        for tail in partitions(n-k,k):yield (k,*tail)
L=[]
for s in range(6):
 for j in (0,2,3,4,5,6):
  for e in range(6):
   if 9*s+8*j+10*e!=52:continue
   for a in partitions(4):
    for b in partitions(j):
     r=28-len(a)+22+9*s+5*j-len(b)+6*e
     if r<=85:L.append((s,j,e,a,b,r))
assert L==[(0,4,2,(2,2),(2,2),78),(0,4,2,(2,2),(4,),79),(0,4,2,(4,),(2,2),79),(0,4,2,(4,),(4,),80)]
print(L)
