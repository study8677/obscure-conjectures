from fractions import Fraction as F
n,d,h,a,b,c,H=285,72,73,10,60,76,102
t=b*c
A,B=[n*(x*x+(1-b-c)*x+t)-t for x in (d,h)]
assert (A,B)==(570*4,570*9) and B>t and H>a
P=(2*(n-H)-3*H)//4
N=n-H-P
assert (H,P,N)==(102,15,168) and 3*H+2*P-2*N==0
assert [(u,v) for u in range(5) for v in range(6) if 5*u+4*v==20]==[(0,5),(4,0)]
wH,wP,wN=112,-952,17
assert H*wH+P*wP+N*wN==0 and H*3*wH+P*2*wP-N*2*wN==0
W=H*wH**2+P*wP**2+N*wN**2
assert 4*(wN-wH)==-380 and 5*(wN-wP)==4845
assert (wP-wH)*4+(wP-wN)==-5225 and -20*(wP-wH)==21280
assert (wH-wP)*(-5)+(wH-wN)==-5225 and 30*(wH-wP)==31920

def balanced(k,total,bias,slope):
    u,r=divmod(total,k)
    return (k-r)*(bias+slope*u)**2+r*(bias+slope*(u+1))**2

live=[]
for m in range(N+1):
    hn,pn,hp=4*m,5*(N-m),30*H-20*m
    if not(0<=hn<=H*N and 0<=pn<=P*N and 0<=hp<=H*P):
        continue
    R=F(hn*(wH-wN)**2+pn*(wP-wN)**2+hp*(wH-wP)**2,W)
    if not b<=R<=c:
        continue
    live.append(m)
    target=(R-b)*(c-R)*W
    floor=m*(-380-wN*R)**2+(N-m)*(4845-wN*R)**2
    floor+=balanced(P,pn,21280-wP*R,-5225)
    floor+=balanced(H,hn,31920-wH*R,-5225)
    assert floor>target
    print('m',m,'R',R,'positive variance gap',floor-target)
assert live==list(range(115,123))
print('rank-one row excluded')
