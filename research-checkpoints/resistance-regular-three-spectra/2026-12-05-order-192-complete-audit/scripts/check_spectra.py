"""Check that the published certificate catalogue covers corrected order-192 inputs."""
from pathlib import Path
from ast import literal_eval
import sys,re,collections
root=Path(sys.argv[1])
base=root/'2026-12-05-order-192-first'
sys.path.insert(0,str(base))
from simple_screen import test
lower=set((base/'LOW_RANK_CASES.list').read_text().split())
assert len(lower)==22
extra={}
for line in Path('spectra-map.tsv').read_text().splitlines():
    *key,label,entry=line.split()
    k=tuple(map(int,key));assert k not in extra and len(k)==6
    assert '/' not in label and '/' not in entry
    extra[k]=(label,entry)
assert len(extra)==12
corr=root/'2026-12-05-quadratic-projector-correction'/'CANDIDATES.txt'
counts=collections.Counter(); seen=set();used=set()
for line in corr.read_text().splitlines():
    if not line.startswith('survivor 192 '):continue
    m=re.fullmatch(r'survivor (192) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)',line)
    assert m is not None, 'corrected order-192 list changed'
    n,d,e=map(int,m.groups()[:3]);r,ms=map(literal_eval,m.groups()[3:5]);h=int(m[6]);k=(d,e,*r,ms[0])
    assert k not in seen;seen.add(k)
    code=f'{n}_{d}_{e}_{ms[0]}'+('_x4' if r[0]==4 and (d,e) in ((33,34),(57,58)) else '')
    if test(n,d,e,r,ms,h) is not None: counts['simple projector']+=1
    elif code in lower:
        counts['rank two or three']+=1; used.add(code)
    elif code=='192_17_18_4':
        counts['first rank four']+=1
    elif code=='192_17_18_7':
        counts['rank seven parity']+=1
    else:
        assert k in extra
        del extra[k]
        counts['other checkpoints']+=1
assert not extra and used==lower
assert counts=={'simple projector':11,'rank two or three':22,'first rank four':1,'rank seven parity':1,'other checkpoints':12}
print(dict(counts))
print(f'{len(seen)} corrected spectra accounted for')
