from fractions import Fraction as F
from math import comb
n=210; lo=23; hi=28; a,b,c=1,21,30
v=F(b*c,n)
B=lambda d: d*d+d-(b+c)*d+b*c-v
assert (B(lo),B(hi))==(6,11)
he=int(B(hi)+2*hi-b-c+v)
hn=int(B(hi)+v)
offset=hi+lo-b-c+v
me=max(q for q in range(hi+1) if (q-offset)**2<=B(lo)*B(hi))
loss=B(hi)+offset-me
assert (he,hn,me,loss)==(19,14,11,3)
W=(a+b+c)*(hi*hi+hi)-(a*b+a*c+b*c)*hi+a*b*c-F(a*b*c,n)
S=hi**3+3*hi*hi-W
assert S==521
ks=[k for k in range(int(a*B(hi)//loss)+1) if (S-(hi-lo)*k)%2==0]
assert ks==[1,3]
for k in ks:
 m=hi-k; T=(S-(hi-lo)*k)//2
 needed=T-me*k
 exc=(m*m)//4+2*m
 ordinary=max(comb(a0-1,2)+comb(b0-1,2)+(a0-1)
              for a0 in range(1,(m+2)//2+1)
              if (b0:=m+2-a0)<=he+2)
 assert max(exc,ordinary)<needed
 assert m>hn
 print(k,m,needed,exc,ordinary,"no attachment")
print("Degree-23/28 spectrum at order 210 excluded.")
