import certify_frames as cf
from itertools import zip_longest
import json,sys
key='198_15_16_6'
cf.CASES[key]=(6,198,15,16,3,11,18,90,108,120,1,3)
with open(sys.argv[1]) as f:
    n=0
    for i,(row,line) in enumerate(zip_longest(sys.stdin,f)):
        assert row is not None and line is not None
        j,tag,w=json.loads(line)
        assert j==i and tag=='P' and cf.projection_check(key,cf.data(key,row),w)
        n+=1
assert n==1454
print(n,'exact projections')
