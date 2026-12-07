from pathlib import Path
import json,runpy,sys
here=Path(__file__).resolve().parents[1]
previous=here.parent/'2026-12-07-order-325-common-high-incidence-exclusion'
sys.path.insert(0,str(previous/'scripts'))
prior=runpy.run_path(str(previous/'scripts/check.py'),run_name='__prior_checkpoint__')
key='1,19,20,20,20,21,22'
remaining=prior['rest']-prior['cert'].keys()
assert len(remaining)==29 and key in remaining
tree=json.loads((here/'certificate.json').read_text())
n=prior['check_profile'](key,tree)
assert n['leaf']==11 and n['residue']==1 and sum(n.values())==23
print('extra exact exclusion; residual profiles',len(remaining-{key}))
