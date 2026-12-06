from fractions import Fraction as F
for n,d,h,a,b,c,H in [(252,25,26,3,21,28,4),(252,25,26,6,18,28,4)]:
 z=F(b*c,n)
 def D(x): return x*x+x-(b+c)*x+b*c-z
 off=d+h-b-c+z
 W=max(w for w in range(d) if (w-off)**2<=D(d)*D(h))
 delta=D(h)+off-W
 assert delta>0
 upper=a*D(h)//delta
 lower=h-H+1
 assert lower>upper
 print(n,d,h,a,'high count',H,'mixed codegree cap',W,'mixed degree min',lower,'max',upper)
