from fractions import Fraction as F
for v in range(17,100):
    assert 2*(3-F(9,v))-3>1
q=6
for bound in (5,4):
    q=min(q,(3+F(q*q,16)).__floor__())
    assert q==bound
assert 3*F(12,16)-F(4,16)==2
marks=4*39+8*9-2*36
trace=2*36+F(3,4)*marks
middle=(trace-9*15-F(30*3)/F(25,3))/25
assert marks==156 and trace==189 and middle==F(216,125)
print(f"{marks=} {trace=} middle_trace_lower={middle}")
