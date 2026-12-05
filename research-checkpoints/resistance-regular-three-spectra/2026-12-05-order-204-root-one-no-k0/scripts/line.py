from math import comb
# For a base edge its incident weights sum to 17. Only hosts of
# weight at most 11 may have even one attachment pair.
candidates=[]
for a in range(1,9):
    b=17-a
    x=comb(a-1,2)+comb(b-1,2)
    ma=(a-1)//2 if a<=11 else 0
    mb=(b-1)//2 if b<=11 else 0
    if x-ma-mb<=71<=x:candidates.append((a,b))
assert not candidates
print("generalized line weight pairs: zero admissible")
