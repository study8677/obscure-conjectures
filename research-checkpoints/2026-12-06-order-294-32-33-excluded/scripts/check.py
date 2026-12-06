from fractions import Fraction as F
from wedge import run,o
R=(294,32,33,(7,24,35),(5,53,235),124)
n,d,h,(a,b,c),m,H=R
z=F(b*c,n)
diag=lambda v:v*v+(1-b-c)*v+b*c-z
off=d+h-b-c+z
W=max(k for k in range(d+1)if(k-off)**2<=diag(h)*diag(d))
delta=diag(h)+off-W
assert int(a*diag(h)/delta)==17 and h-17==16
assert int(diag(h)+z)==15
print('Every high has at least 16 high neighbors; attachments share more than the codegree cap 15.')
A=o.get(R,False)
print('Preliminary ordinary:',sorted(A))
for _ in range(10):
    M=run(R,A,False)
    S={(u,v)for _,u,v,t in M}
    if S==A:break
    A=S
assert not A
print('Ordinary modes: 0.')
assert H>36
assert 172**2-16*1944<0
S=[s for s in range(17,H+1)if (2*s-18)**2<=6*(20*s-324)and (2*F(s,18)).denominator==1]
assert S==[27] and H%27
print('E6 excluded; E7 16-regular component sizes after dual norm integrality:',S)
print('Total highs',H,'not divisible by 27; spectrum excluded.')
