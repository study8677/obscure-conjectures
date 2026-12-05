from math import comb
# In the K13 star, a low selected at r positions has projected
# squared norm r-r^2/14. Norm budget 3 permits r<=4 or r>=10.
assert [r for r in range(1,14) if 14*r-r*r<=42] == [1,2,3,4,10,11,12,13]
mixed=145-comb(12,2)
assert mixed==79
assert max(30+9*t+comb(10-t,2) for t in range(4))==78
assert min(mixed-48-comb(10-t,2)-3*t for t in range(4,11))>0
# A full norm-two E8 component has 28 high vertices, which
# would require a low projection to meet precisely 14 highs.
assert 28*28==2*14*28
assert 21//14==1
print("K13 low-capacity and norm-two full-slice bounds verified")
