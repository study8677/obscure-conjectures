from itertools import zip_longest
from collections import Counter
import certify_frames as cf
import json,sys
cf.CASES['144_15_16_5']=(5,144,15,16,2,12,18,68,76,320,2,5)
label='144_15_16_5'
k,raw,ledger=sys.argv[1:]
count=Counter()
with open(raw) as r,open(ledger) as c:
    for i,(line,cert) in enumerate(zip_longest(r,c)):
        assert line is not None and cert is not None
        seq,mode,*data=json.loads(cert)
        assert seq==i
        basis=cf.data(label,line)
        if mode=='PROJECTION':
            assert len(data)==1 and tuple(data[0])==cf.projection(label,basis)
        else:
            assert mode=='FARKAS' and len(data)==2 and data[0] in ([],list(range(5)))
            assert cf.verify(cf.constraints(label,basis,tuple(data[0])),data[1])
        count[mode]+=1
print(k,count['PROJECTION'],count['FARKAS'],sum(count.values()))
