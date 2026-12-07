import sys
from fractions import Fraction as F
kept=set()
for line in open(sys.argv[1]):
    t,a,b,r,m,p,c=line.split()
    a,b,r,m,p,c=map(int,(a,b,r,m,p,c))
    if t in {'S','D','G','F','V'} or p!=1 or c>2825000:
        continue
    if F(m)+9*(F(113,40)-F(c,1000000))>=55:
        kept.add((t,a,b,r,m,p,c))
assert kept=={('O',11,0,11,55,1,2750000)}
for s in range(35,41):
    v=s+5
    assert F(3*(v-3),v)>F(9,4)
    assert F(v-1,v)*3>F(9,4)
    assert (F(36,5)-F(5*s,v)-F(11,4))*F(9,4)<F(5,4)**2
print('Only O(11,55) can supply the outside order; its half-integral low is impossible.')
