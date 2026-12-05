from itertools import zip_longest
from collections import Counter
import certify_frames as cf
import json,sys
cf.CASES['144_23_24_3']=(3,144,23,24,4,18,26,84,60,1232,4,1)
cf.CASES['144_21_22_4']=(4,144,21,22,2,18,24,88,56,352,1,1)
label,raw,ledger=sys.argv[1:]
rank=cf.CASES[label][0]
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
            assert mode=='FARKAS' and len(data)==2 and data[0] in ([],list(range(rank)))
            assert cf.verify(cf.constraints(label,basis,tuple(data[0])),data[1])
        count[mode]+=1
proj,farkas={'144_23_24_3':(74,110),'144_21_22_4':(14503,175)}[label]
assert count=={'PROJECTION':proj,'FARKAS':farkas}
print(label,proj,farkas,proj+farkas)
