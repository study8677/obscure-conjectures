"""Select original generator indices named in an ordered certificate ledger."""
import json,sys
source,ledger=sys.argv[1:]
last=-1
with open(source) as r,open(ledger) as c:
    for v in c:
        j,proof=json.loads(v)
        assert j>last and proof is not None
        last=j
        for s in r:
            k=int(s.split('\t',1)[0])
            if k==j:
                sys.stdout.write(s)
                break
            assert k<j
        else:
            raise ValueError(f'Missing selected row {j}')
