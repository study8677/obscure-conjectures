from collections import Counter
from itertools import zip_longest
import certify_frames as cf
from constraints_floor import LABEL,constraints
import json,sys
raw,cert,projection,farkas=sys.argv[1:]
count=Counter()
with open(raw) as r,open(cert) as c:
    for i,(row,line) in enumerate(zip_longest(r,c)):
        assert row is not None and line is not None
        seq,mode,*contents=json.loads(line)
        assert seq==i
        data=cf.data(LABEL,row)
        if mode=='PROJECTION':
            assert len(contents)==1 and tuple(contents[0])==cf.projection(LABEL,data)
        else:
            assert mode=='FARKAS' and len(contents)==2 and contents[0] in ([],list(range(5)))
            assert cf.verify(constraints(data,tuple(contents[0])),contents[1])
        count[mode]+=1
assert count['PROJECTION']==int(projection) and count['FARKAS']==int(farkas)
