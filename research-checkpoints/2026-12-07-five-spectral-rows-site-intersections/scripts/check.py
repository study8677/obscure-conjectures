from math import comb
ROWS=[
 (324,23,25,4,18,27,False),
 (324,31,34,3,27,36,True),
 (324,41,43,4,36,45,False),
 (325,32,33,5,26,35,False),
 (325,36,37,5,30,39,False)]
def choose(n,k):
 return comb(n,k) if n>=k>=0 else 0
def mixed_cap(N,L,H,x,y,Q):
 l=Q-L
 a=x+y+Q; b=x*y+x*Q+y*Q; p=x*y*Q
 assert p%N==0
 base=L**3+3*L*L-a*(L*L+L)+b*L-p+p//N
 Tmax=(base+(H-L)*L)//2
 return max(n for n in range(H+2) if comb(n,2)<=Tmax)
def options(row,adj,parity):
 N,L,H,x,y,Q,_=row
 l=Q-L; K=l*l+L-9*l; S=Q-x
 cap=mixed_cap(N,L,H,x,y,Q)
 dh=H-7-adj
 out=[]
 for c in range(2,dh+1):
  u={}
  for n in range(dh-c+1):
   E=[2*e for e in range(comb(n,2)+1)
      if (2*e)**2 <= (K-c)*n*n*(n-1)+(10-2*l)*n*(2*e)
      and n*n*c <= (c+1)*(l*n+2*e)]
   if E:u[n]=max(E)
  for s in u:
   for t in u:
    if s<t or (parity and (s-t)%2):continue
    for a in range(c,dh+1):
     b=a+s-t
     if b>dh or s>dh-a or t>dh-b:continue
     f=lambda d:(d-9)*(d-S)
     v=f(a)+f(b)+a+b-2*c-(S+9-l)*(s+t)
     lo=v+2*(s*(2*c-b)+t*(2*c-a))-2*s*t
     hi=v+2*(s*min(a,cap)+t*min(b,cap))+u[s]+u[t]
     if lo<=0<=hi:out.append((c,a,b,s,t))
 return out
for row in ROWS:
 for adj in (0,1):
  r=options(row,adj,False)
  assert not any(b>=10 for c,a,b,s,t in r)
  assert not any(c>9 or c==9 and (a,b)!=(9,9) for c,a,b,s,t in r)
  assert not any(a==b==9 and c!=9 for c,a,b,s,t in r)
  print(row[0],row[1],row[2],adj,mixed_cap(*row[:6]),len(r))
