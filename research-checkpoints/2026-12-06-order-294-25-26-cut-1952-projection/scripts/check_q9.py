from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json
import sys
from exception import colors, input, iso, profiles, rref
from model import q9
A=json.loads(Path(sys.argv[3]).read_text())
assert len(A)==12 and Counter(map(sum,A))=={6:9,8:3}
Z,c=colors(A)
C={i for i,_ in (json.loads(l) for l in Path(sys.argv[2]).read_text().splitlines())}
matched=0
for i,G in input():
    if i not in C and Counter(map(sum,G))=={6:9,8:3}:
        D,d=colors(G)
        assert c==d and iso(A,G,Z,D) is not None
        matched+=1
assert matched==1
Q=[[2 if i==j else x for j,x in enumerate(row)]for i,row in enumerate(A)]
assert rref(Q)[0]==6
M={0:F(0)}
for x,c,_ in profiles(Q):
    p=sum(x)
    M[p]=min(M.get(p,F(3)),c)
assert sorted(M.items())==q9
print("Unique retained mixed nine-high exceptional class and its exact mask table verified.")
