from pathlib import Path
import json,runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-count-tree-c4'
T=runpy.run_path(str(prior/'scripts/check.py'),run_name='__prior_exact_count_trees__')
key='1,19,19,20,20,22,22'
S=T['T']
assert key in T['remaining'] and key!=T['key']
assert key in S['C']['cert'] and key not in S['cert']
assert key not in S['S']['cert'] and key!=S['S']['t']['profile']
n=S['check'](key,json.loads((base/'certificate.json').read_text()))
assert sum(n.values())==41 and n['leaf']==19 and n['gram']==1 and n['residue']==1
print('Profiles remaining',len(T['remaining'])-2)
