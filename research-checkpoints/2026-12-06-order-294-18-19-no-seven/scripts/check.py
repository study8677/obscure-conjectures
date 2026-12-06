from fractions import Fraction as F
from math import comb,ceil
n,a,b,c=294,3,14,21
lam=(a-b)*(a-c);D=8
assert lam==198
assert (lam*D)//(D*D)==24
assert [s for s in range(7,25)if s%7==s%2==0]==[14]
coact_cross=9+7-4
coact_row=9+7-(4+5)
assert coact_cross==12 and coact_row==7
S=7*12
T=S+2*comb(7,2)*coact_row
Nmin=ceil(F(S*S,T))
Nmax=(lam*D-14*D*D)//36
assert (Nmin,Nmax)==(19,19)
rest_square=lam*D-14*D*D-19*36
rest_sum=14*D+19*6
assert (rest_square,rest_sum)==(4,226)
assert rest_square<rest_sum
print('Weight-seven component must be the 14-high K₂,₇ line graph.')
print('Exactly 19 neighboring lows required; other pairing squares sum to 4 but absolute sum must reach 226.')
print('No weight-seven host survives.')
assert 4*5*D*D+12*36>lam*D
print('Weight-four host: frame mass at least',4*5*D*D+12*36,'above',lam*D)
print('No weight-four host survives either.')
