from pathlib import Path
import json,sys
p=Path(__file__).resolve().parents[1]/'certificates'
R=json.loads((p/'input.json').read_text())['remaining']
assert len(R)==30
K=[f'320-{d}-{h}-a{a}-H{H}'for _,d,h,(a,b,c),(u,v,w),H in R if u<=3]
assert K==(p.parent/'scripts/keys.txt').read_text().splitlines() and len(K)==9
left=[r for r in R if r[4][0]>3]
out={'small_rank_rows_excluded':K,'remaining':left}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert out==json.loads((p/'certificate.json').read_text())
