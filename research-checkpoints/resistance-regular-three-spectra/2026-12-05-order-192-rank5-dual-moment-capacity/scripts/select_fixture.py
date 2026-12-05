import sys
from itertools import zip_longest
idx,raw,ledger,sample,expected=sys.argv[1:]
sizes=list(map(int,open(idx)))
assert sizes==sorted(set(sizes))
wanted=set(sizes)
j=0
with open(raw) as a,open(ledger) as b,open(sample,'w') as c,open(expected,'w') as d:
    for i,(row,s) in enumerate(zip_longest(a,b)):
        assert row is not None and s is not None
        if i in wanted:
            k,label=s.split()
            assert int(k)==i
            c.write(row)
            d.write(f'{j} {label}\n')
            j+=1
assert j==len(sizes)
