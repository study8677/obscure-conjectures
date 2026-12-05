import sys,json
from itertools import zip_longest
import certify_frames as cf
K='108_15_16_4'
cf.CASES[K]=(4,108,15,16,2,12,18,4,104,160,1,1)
counts={}
with open(sys.argv[1]) as rows,open(sys.argv[2]) as proofs:
    for row,p in zip_longest(rows,proofs):
        assert row is not None and p is not None
        raw_id,data=row.split(" ",1);j,mode,*proof=json.loads(p)
        assert int(raw_id)==j
        B=cf.data(K,data)
        if mode=='PROJECTION':
            assert len(proof)==1 and tuple(proof[0])==cf.projection(K,B)
        else:
            assert mode=='FARKAS' and len(proof)==2 and proof[0] in [[],[0,1,2,3]]
            assert cf.verify(cf.constraints(K,B,tuple(proof[0])),proof[1])
        counts[mode]=counts.get(mode,0)+1
assert sum(counts.values())==1679
print(counts)
