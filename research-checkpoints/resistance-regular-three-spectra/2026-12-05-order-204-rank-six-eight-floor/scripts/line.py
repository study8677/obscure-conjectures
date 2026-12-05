from math import comb
p=[]
for a in range(1,10):
 b=18-a
 if a<=b<=16:
    u=comb(a-1,2)+comb(b-1,2)+a-1
    if u>=147-6*12:p.append((a,b,u))
assert p==[(2,16,106),(3,15,94),(4,14,84),(5,13,76)]
assert 17*6>92
assert 147-106>15+6+15
assert 3*(11-4)>30-6*2 and 4*(11-5)>30-6*2
assert 147-(1+91)==14*2+2*6+15
assert 6*10-(30-2*8)==46
assert 24**2==6*96
assert 8+4*6+2*2>30
print("exact generalized-line neighborhood inequalities verified")
