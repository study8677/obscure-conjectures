from pathlib import Path
import json,base64,zlib,hashlib,runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-five-sign-parity-packing'
S=runpy.run_path(str(prior/'scripts/check.py'),run_name='__five_sign_replay__')
key='1,19,20,21,23,23,23'
T=S['S']
remaining=set(T['C']['cert'])-set(T['S']['cert'])-{T['S']['t']['profile']}-set(T['cert'])-{S['key']}
assert key in remaining and len(remaining)==11

manifest=json.loads((base/'manifest.json').read_text())
q=b''
for i,h in enumerate(manifest['chunks']):
    x=(base/'certificates'/f'{i:03}.txt').read_bytes()
    assert hashlib.sha256(x).hexdigest()==h
    q+=x
raw=zlib.decompress(base64.b64decode(q,validate=True))
assert hashlib.sha256(raw).hexdigest()==manifest['sha256']
n=T['check'](key,json.loads(raw))
assert sum(n.values())==1519 and n['leaf']==573 and n['gram']==141 and n['residue']==46
print('Profiles remaining',len(remaining)-1)
