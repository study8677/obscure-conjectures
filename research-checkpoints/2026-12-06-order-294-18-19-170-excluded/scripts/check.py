import attach_check
import e7max15
import e7more
from wedge import run
from fractions import Fraction as F
R=(294,18,19,(3,14,21),(10,73,210),170)
A={(a,b)for a in range(1,12)for b in range(a,12)if a+b in (13,15)}
assert not run(R,A,True)
print('Pure ordinary k=6 or 8 modes: none.')
H=170
assert min(2+max(11-2*p,11-2*q)+p+q for p in range(1,6)for q in range(1,6))==13>12
assert (8+10)/2==9
assert F(21*H*(294-H),294)<9*H
print('Mixed cut lower bound',9*H,'above upper bound',F(21*H*(294-H),294))
print('Order 294, degree 18/19, 170 highs excluded.')
