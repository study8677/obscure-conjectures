import json,sys
source,*ledgers=sys.argv[1:]
known={}
for ledger in ledgers:
    with open(ledger) as f:
        for line in f:
            i,proof=json.loads(line)
            assert i not in known and proof is not None
            known[i]=line
with open(source) as f:
    last=-1
    for row in f:
        idx=int(row.split('\t',1)[0])
        assert idx>last and idx in known
        sys.stdout.write(known[idx])
        last=idx
