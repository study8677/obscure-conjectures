from itertools import zip_longest
from collections import Counter
import certify_frames as cf
import sys,json
cf.CASES['196_24_26_4']=(4,196,24,26,2,21,28,143,53,494,1,1)
cf.CASES['196_31_33_4']=(4,196,31,33,2,28,35,24,172,858,1,1)
key,certificate=sys.argv[1:]
c=Counter()
with open(certificate) as f:
    for i,(row,line) in enumerate(zip_longest(sys.stdin,f)):
        assert row is not None and line is not None
        j,tag,data=json.loads(line);assert j==i
        base=cf.data(key,row)
        if tag=='P':assert cf.projection_check(key,base,data)
        else:
            assert tag in ('F','N')
            assert cf.verify(cf.constraints(key,base,() if tag=='F' else list(range(4))),data)
        c[tag]+=1
print(key,c['P'],c['F'],c['N'],sum(c.values()))
