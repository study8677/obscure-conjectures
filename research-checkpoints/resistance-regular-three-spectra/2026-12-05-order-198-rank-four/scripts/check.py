from itertools import zip_longest
from collections import Counter
import certify_frames as cf
import sys,json
key='198_28_31_4'
cf.CASES[key]=(4,198,28,31,3,24,33,6,192,630,1,1)
assert 10*18>39 and 10*9-18*3>12
assert 9*17>39 and 9*8-19*3>12
n=Counter()
with open(sys.argv[1]) as r,open(sys.argv[2]) as c:
    for i,(row,line) in enumerate(zip_longest(r,c)):
        assert row is not None and line is not None
        j,tag,data=json.loads(line);assert i==j
        G=cf.data(key,row)
        if tag=='P':assert cf.projection_check(key,G,data)
        else:
            assert tag=='F'
            assert cf.verify(cf.constraints(key,G),data)
        n[tag]+=1
assert n=={'P':20354,'F':1}
print('20355 bases: 20354 exact projection witnesses and one exact frame contradiction')
