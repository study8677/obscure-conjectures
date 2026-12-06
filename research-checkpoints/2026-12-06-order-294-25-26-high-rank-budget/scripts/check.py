from fractions import Fraction as F
rank=1+8+76
assert rank==85 and 8*11>rank
assert rank-7*11==8 and 122-7*11==45>28 and 8<2*6 and 7*11+9>rank
assert 2013-F(11,2)*6==1980
assert 13+9+6*11>rank
assert rank-(13+9+5*11)==8 and 122-13-16-5*11==38>28
assert 13+9+5*11+9>rank
assert 2013-F(11,2)*4-F(65,2)+24==F(3965,2)>1978
print('rank 85; eight spare dimensions can hold at most one exceptional component of size at most 28')
print('at cut <=1978 the indicated ordinary component list forces one 13-clique and no K8,2')
