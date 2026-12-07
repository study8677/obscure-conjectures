from fractions import Fraction as F
from functools import lru_cache
from weights2 import model
def comark(v,L,z):
 h=F(2*z,v);n=2-F(4,v);lo=2-F(2*L,v)
 R=F(1,12)+(lo-h/12)**2/(n-h*h/12)
 return min(103,int(3/(R-1)))if R>1 else 103
@lru_cache(None)
def rows(a,b):
 X,C,D,f,g,L=model(a,b);v=a+b
 out=set()
 for A,B,m,e,x2,u,w,y,z in X:
    ex=u+w-F(A*A,a);ey=y+z-F(B*B,b)
    out.add((1,A,B,-e,-x2,x2,ex,ey,-ex-ey,-u*y,-u*(u-1)//2,-y*(y-1)//2))
 return sorted(out)
def rhs(a,b,N,k):
 v=a+b;C=F(a*b,v);D=12-C;L=4 if v>=26 else 5
 U=107-2*N+9*v-F(3,2)*D
 V=23*D+D*D/3-(221-N)
 z=9*D+F(3,2)*D*D-(221-N)
 ex=9*(a-1)-N*F(a-1,a);ey=9*(b-1)-N*F(b-1,b)
 T=N*(F(a-1,a)+F(b-1,b))-9*(v-2)-98
 return (103,a*k-N,b*(27-k)-N,-U,-V,z,ex,ey,T,-3*(a*b-N),-a*(a-1)//2*comark(v,L,b),-b*(b-1)//2*comark(v,L,a))
def region(k):return -2 if k<0 else -1 if k<9 else 0 if k<19 else 1 if k<=27 else 2
@lru_cache(None)
def nrows(a,b):
 X,C,D,f,g,L=model(a,b);v=a+b
 out=set()
 for A,B,m,e,x2,u,w,y,z in X:
    ex=u+w-F(A*A,a);ey=y+z-F(B*B,b)
    out.add((1,A,B,-e,-x2,x2,ex,ey,-ex-ey,-u*y,-u*(u-1)//2,-y*(y-1)//2,w,z,w*y,u*z))
 return sorted(out)
def nrhs(a,b,N,k,R):
 X,C,D,f,g,L=model(a,b)
 nA=0 if R>=0 else a if R==-2 else a-1
 nB=0 if R<=0 else b if R==2 else b-1
 mA=0 if not nA else N if nA==a else N-min(b,f-1 if nA==a else 23)
 mB=0 if not nB else N if nB==b else N-min(a,g-1 if nB==b else 23)
 return (*rhs(a,b,N,k),nA,nB,mA,mB)
