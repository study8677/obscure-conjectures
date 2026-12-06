from fractions import Fraction as F
t=12;n=320;H=60
base=8*t+40*F(t,4)/F(20,3)
assert base==114
lower=24*t
upper=base+36*5
outside=5-(lower-base)/36
assert (lower,upper,outside)==(288,294,F(1,6))
assert 36*outside*2<28 and 36*outside*3<24
exception=(upper-lower)//2
assert exception==3
assert (n-H-exception)-3*exception==248>lower-2*H==168
print('twelve-axis trace: 288..294; low coordinate sum required 168, minimum 248')
print('twelve-axis nonbipartite attachment-free base excluded')
