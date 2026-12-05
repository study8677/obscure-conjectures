from itertools import zip_longest
from collections import Counter
import certify_frames as cf
import sys,json,runpy
cf.CASES['195_45_48_2']=(2,195,45,48,5,39,50,56,139,1530,1,1)
cf.CASES['195_47_48_2']=(2,195,47,48,7,39,50,164,31,1376,1,1)
key,raw,ledger,tail=sys.argv[1:5]
count=Counter()
with open(raw) as r,open(ledger) as f:
    for i,(row,c) in enumerate(zip_longest(r,f)):
        assert row is not None and c is not None
        j,tag,desc=json.loads(c);assert i==j
        base=cf.data(key,row)
        if tag=='P':assert cf.projection_check(key,base,desc)
        elif tag=='OPEN':assert key=='195_45_48_2' and i==2
        else:
            assert tag=='N'
            assert cf.verify(cf.constraints(key,base,[0,1]),desc)
        count[tag]+=1
if key=='195_45_48_2':
    assert count=={'P':7,'N':1,'OPEN':1}
    sys.argv=[sys.argv[5],key,raw,ledger,tail]
    runpy.run_path(sys.argv[0],run_name='__main__')
    assert json.loads(open(tail).read().splitlines()[-1])=={'CLOSED':6,'REMOVE':1}
else:
    assert count=={'P':2,'N':1}
print(key,dict(count))
