import json
import sys
from itertools import zip_longest
import branches as b

with open(sys.argv[1]) as log:
    n = 0
    for i,(row,witness) in enumerate(zip_longest(sys.stdin,log)):
        assert row is not None and witness is not None
        j,tag,payload=json.loads(witness)
        assert i==j
        if tag=='B':
            b.verify(row,payload)
        else:
            base=b.cf.data(b.key,row)
            if tag=='P':
                assert b.cf.projection_check(b.key,base,payload)
            else:
                assert tag in ('F','N')
                chosen=() if tag=='F' else list(range(6))
                assert b.cf.verify(b.cf.constraints(b.key,base,chosen),payload)
        n+=1
assert n==int(sys.argv[2])
print(f"{n} retained rows excluded by exact tail certificates")
