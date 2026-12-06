from fractions import Fraction as F
H,L=122,172
n=H+L
assert 28*(28-7)*(28-25)==6*n
assert 252-32*34+175*3-6==-317
budget=288*H+143*L-84*F(H*L,n)
cap=2*int(budget//54)
assert cap==1990
slack=budget-27*cap
assert 0<=slack<8
h18=(cap-16*H)//2
l13=(cap-11*L)//2
assert 16*(H-h18)+18*h18==11*(L-l13)+13*l13==cap
print(f'cut budget {budget}, even cut at most {cap}, slack {slack}')
print(f'equality: highs 16/18 = {H-h18}/{h18}; lows 11/13 = {L-l13}/{l13}')
w_sq=126*slack
local=26*18-8*18+18*11-31*18+84*(1-F(H,n))
assert local==F(92,7) and local>0 and h18*local**2>w_sq
print(f'equality contradiction: {h18}*({local})^2 = {h18*local**2} > {w_sq}')
print(f'even cut at most {cap-2}')
