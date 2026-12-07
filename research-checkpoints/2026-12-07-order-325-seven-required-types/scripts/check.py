from pathlib import Path
from itertools import combinations_with_replacement
import json,runpy,sys
base=Path(__file__).resolve().parents[1]
prev=base.parent/'2026-12-07-order-325-fixed-dot-gram-filter'
sys.path.insert(0,str(prev/"scripts"))
S=runpy.run_path(str(prev/'scripts/check.py'),run_name='__fixed_dot_replay__')
cert=json.loads((base/'certificate.json').read_text())
key=cert['profile']
assert key in S['allowed']-S['closed']
bag=cert['types']
assert len(bag)==7 and len(set(bag))==7
steps,end=S['certs'][key]
assert end is None
required={i for i,b,_ in [*S['learned'](key),*steps] if b}
assert set(bag)<=required
I,T,signatures,sh,R=S['layout'](key)
diag={i:3-T[I[i]][0]-T[I[i]][1][-1]**2/R for i in bag}
D={}
for i,j in combinations_with_replacement(bag,2):
    D[i,j]=tuple(sorted(S['G']['pair_dots'](R,sh,T[I[i]],T[I[j]],signatures[I[i]],signatures[I[j]]),key=lambda x:(abs(x),x)))
assert S['search'](bag,D,diag)==(False,cert['visited_prefixes'])
print('Target',key,'incompatible mandatory types',bag)
print('Remaining profiles',len(S['allowed']-S['closed'])-1)
