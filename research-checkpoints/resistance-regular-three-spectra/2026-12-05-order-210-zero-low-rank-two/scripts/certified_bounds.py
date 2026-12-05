from math import isqrt
N=14; M=160; S=1120; a=2;v=6
forced=(a*N)//(N+v+1)
upper=M*N*v+forced*(2*N)*(N-v)
assert forced==1 and upper==13664 and upper<S*N==15680
print("33/40: second moment upper",upper,"required",S*N)
# For the 45+45+45 triangular profile, n_B=n_C=t and n_A=38+t.
poss=[t for t in range(46) if 38+3*t<=46]
assert poss==[0,1,2]
assert 38+max(poss)<44
nonedge_common=2*38-43
assert nonedge_common==33>24
print("44/46: intra-profile degree at most 40, but any missed edge has",nonedge_common,"common highs, above 24.")
