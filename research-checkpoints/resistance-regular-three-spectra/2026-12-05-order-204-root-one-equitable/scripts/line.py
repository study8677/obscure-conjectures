from math import comb
admissible=[]
for a in range(1,8):
 b=15-a
 t=comb(a-1,2)+comb(b-1,2)
 p=((a-1)//2 if a<=11 else 0)+((b-1)//2 if b<=11 else 0)
 if 54<=t and t-p<=70:admissible.append((a,b,t))
assert admissible==[(2,13,66),(3,12,56)]
assert 70-56>2*(2+1)
assert 156*4==48*13
print("generalized line weight bounds and cross-edge equality verified")
