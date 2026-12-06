from fractions import Fraction as F
from math import comb

# Each connected triple component has at least three big hosts and at least 15
# small hosts. All odd triples intersect (three-element subsets of four hosts).
B=18
assert 4-F(16,B)>3            # K<=3
assert 7-F(49,B)>3            # normalized big lift is binary
assert int(F(2)/(1-F(4,B)))==2 # repeated K=2 activates the same pair at most twice
assert F(81,B)-6<0             # three K=3 lifts cannot share a big pair
k=36-15-3
Mmin=(2*8-2*3)//2
Nmax=k-Mmin
upper=14*Nmax+2*4+4*Mmin
lower=2*(405-comb(14,2)-comb(2,2))-23*k
assert (k,Mmin,Nmax,upper,lower)==(18,5,13,210,212)
assert upper<lower
print('Residual-lift host count at least',B)
print('Common triple-small activation at least',Mmin)
print('Common big-host activation at most',Nmax)
print('One-low triangle count: at most',upper,'but at least',lower)
print('The four-weight-15 list is impossible.')
