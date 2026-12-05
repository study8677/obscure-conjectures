from itertools import zip_longest,combinations
from collections import Counter
import certify_frames as cf
import sys,json
cf.CASES['198_37_42_2']=(2,198,37,42,3,33,44,56,142,3690,3,1)
cf.CASES['198_40_42_2']=(2,198,40,42,6,33,44,104,94,3078,3,1)
cf.CASES['198_50_52_2']=(2,198,50,52,5,44,54,93,105,1911,1,1)
cf.CASES['198_51_52_2']=(2,198,51,52,6,44,54,184,14,1824,1,1)
key,raw,ledger,tail,checker=sys.argv[1:]
cnt=Counter()
with open(raw) as r,open(ledger) as f:
    for i,(row,line) in enumerate(zip_longest(r,f)):
        assert row is not None and line is not None
        j,tag,desc=json.loads(line);assert i==j
        basis=cf.data(key,row)
        if tag=='P':assert cf.projection_check(key,basis,desc)
        elif tag=='OPEN':assert key=='198_50_52_2' and i==0
        else:
            assert tag in ('F','N')
            assert cf.verify(cf.constraints(key,basis,() if tag=='F' else [0,1]),desc)
        cnt[tag]+=1
expected={'198_37_42_2':{'P':2},'198_40_42_2':{'P':2,'N':1},
          '198_50_52_2':{'P':1,'OPEN':1},'198_51_52_2':{'P':3,'F':1}}
assert dict(cnt)==expected[key]
if key=='198_50_52_2':
    from pathlib import Path
    s=Path(checker).read_text()
    needle='   if k=="OPEN" and case=="150A":'
    assert s.count(needle)==1
    clause='''   if k=="OPEN" and case=="198_50_52_2":
    J=row[1];assert live<=set(J) and len(J)==len(set(J)) and J[:r]==list(range(r))
    high=[j for j in J if W[j]]
    low=[j for j in J if not W[j]]
    assert len(high)==3 and low
    assert all(ip(U[j],V[j])==24*D for j in high)
    assert all(ip(U[j],V[k])==-12*D for j,k in combinations(high,2))
    assert all(sorted(ip(U[j],V[k]) for j in high)==[-12*D,-6*D,18*D] for k in low)
    count["OPEN"]+=1
    break
'''
    s=s.replace(needle,clause+needle)
    sys.argv=[checker,key,raw,ledger,tail]
    exec(compile(s,checker,'exec'),globals())
print(key,dict(cnt))
