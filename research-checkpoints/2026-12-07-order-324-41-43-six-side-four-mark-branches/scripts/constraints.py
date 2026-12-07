from screen import model
from fractions import Fraction as F
from itertools import product
def cols(K):
    s,N,k,p,f,g=K
    t=6;v=s+t;D=F(36,5)-F(6*s,v);cy=model(s)[5]
    low=2-p
    A0=set()
    for a,b,c,d in product(range(5),repeat=4):
        m=a+b+c+d
        if m>4 or (d and (low>=g or a<low)) or (b and (low>=f or c<low)):continue
        A=a-b;B=c-d;S=A-B
        e=m-F(S*S,v);x=1-F(6*A+s*B,v)
        if m==4 and abs(S)==2:continue
        if m==4 and abs(S)==4:
            u=F(1-B,S)
            if s*u*u+t*(1-u)**2>F(36,5):continue
        if x*x<=D*(4-e):A0.add((1,A,B,-e,-x*x,-a*c,-c*(c-1)//2))
    U=187-2*N+9*v-5*D;V=41*D+F(5,9)*D*D-(172-N)
    return sorted(A0),(152,s*k-N,6*(45-k)-N,-U,-V,-3*(6*s-N),-15*cy)
def marks(K):
 s,N,k,p,f,g=K;v=s+6;D=F(36,5)-F(6*s,v);low=2-p
 for a,b,c,d in product(range(5),repeat=4):
  m=a+b+c+d
  if m>4 or (d and (low>=g or a<low)) or (b and (low>=f or c<low)):continue
  A=a-b;B=c-d;S=A-B
  e=m-F(S*S,v);x=1-F(6*A+s*B,v)
  if m==4 and abs(S)==2:continue
  if x*x<=D*(4-e):yield a,b,c,d,m,A,B,S,e,x
def pure(K):
  s,N,k,p,f,g=K;v=s+6;D=F(36,5)-F(6*s,v);cy=model(s)[5]
  T={(1,A,B,-e,-x*x,-a*c,-c*(c-1)//2)for a,b,c,d,m,A,B,S,e,x in marks(K)if m!=4 or not S}
  return sorted(T),(152,s*k-N,6*(45-k)-N,-(187-2*N+9*v-5*D),-(41*D+F(5,9)*D*D-(172-N)),-3*(6*s-N),-15*cy)
def plus(K,u,sg):
  s,N,k,p,f,g=K;v=s+6;D=F(36,5)-s*u*u-6*(1-u)**2;C=(s*u-6*(1-u))/4
  cy=model(s)[5]
  T=set()
  for a,b,c,d,m,A,B,S,e,x in marks(K):
    for J in (-1,0,1):
      n=m+F(J*S,2)+F(v*J*J,16)
      y=1-u*A-(1-u)*B-C*J
      anchor=int(m==4 and S==4*sg and u*A+(1-u)*B==1 and J==0)
      if n<=4 and y*y<=D*(4-n):
        T.add((1,0,A,B,J,-n,-y*y,y*y,anchor,-a*c,-c*(c-1)//2))
  for J in (0,sg):
      n=F(v*J*J,16);y=1-C*J
      if n<=2 and y*y<=D*(2-n):
        T.add((0,1,0,0,J,-n,-y*y,y*y,0,0,0))
  return sorted(T),(152,172-N,s*k-N,6*(45-k)-N,4*(45*u-k),-(196-2*N+9*v-5*D),-(41*D+F(5,9)*D*D),9*D+5*D*D,1,-3*(6*s-N),-15*cy)
def choices(K):
  s,N,k,p,f,g=K
  for u,sg in sorted({(F(1-B,S),S//4)for a,b,c,d,m,A,B,S,e,x in marks(K)if m==4 and abs(S)==4}):
      if s*u*u+6*(1-u)**2<=F(36,5): yield u,sg
