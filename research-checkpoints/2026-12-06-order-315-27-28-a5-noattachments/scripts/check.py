from ast import literal_eval
from sys import argv
from fractions import Fraction as F
n,h,k,a,b,c,J=315,28,20,5,21,30,10
P=lambda d:d*d+d-(b+c)*d+b*c-2
assert (P(27),P(h))==(7,12)
assert 3*k==a*P(h) and (a*P(h))//3==20
assert J==h-k+2 and 14-(J-2)==6
M=2*k-6
used=J*P(h)**2+M*9**2
s=J*P(h)+M*9
squares=(b-a)*(c-a)*P(h)-used
assert (n-J-M,used,s,squares)==(271,4194,426,606)
assert F(s*s,n-J-M)>squares
print(f'host weight {J}: {s*s} > {(n-J-M)*squares}; no attachment')
seq=[literal_eval(l[5:l.index(')')+1])for l in open(argv[1]) if l.startswith('OPEN ')]
assert len(seq)==len(set(seq))==63
rem=[r for r in seq if r[2]==0 and r[3]==0]
assert len(rem)==48
print(f'ordinary marked modes {len(seq)}; remove ports with opposite pairs {len(seq)-len(rem)}; open {len(rem)}')
for r in rem:print(r)
