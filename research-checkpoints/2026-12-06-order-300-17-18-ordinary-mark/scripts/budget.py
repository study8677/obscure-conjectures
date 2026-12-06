import ordinary
from fractions import Fraction
from math import comb
R,C=ordinary.go()
assert R==[(1,14,0,0,0,5),(1,12,0,0,0,7)]
assert C=={"triangle":315,"deficit":48}
B=(20*192*108)//300//192
assert B==7
p=11;s=266;cap=p*s
# K14: pairwise class coactivation one, K12: pairwise coactivation three.
C14=14*121+Fraction((14*44)**2,14*5+2*comb(14,2))
C12=12*121+Fraction((12*66)**2,12*7+6*comb(12,2))+12*11+7*6
assert (C14,C12,cap)==(Fraction(28798,9),Fraction(14664,5),2926)
assert min(C14,C12)>cap
print("ordinary roster",R)
print("K14 lower bound",C14,"K12 lower bound",C12,"cap",cap)
print("A low-mixed-degree mark cannot belong to an ordinary component.")
