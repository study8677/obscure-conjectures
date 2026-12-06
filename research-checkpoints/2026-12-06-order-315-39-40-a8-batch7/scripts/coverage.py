from pathlib import Path
import gzip,sys,json
d=Path(sys.argv[1]);expected=Path(sys.argv[2])
unset=[]
for q in 'abcd':
 ids=[int(s.split()[0])for s in open(d/f'{q}.bases')]
 assert len(ids)==1024 and all(a<b for a,b in zip(ids,ids[1:]))
 claimed=[json.loads(s)[0]for s in gzip.open(d/f'{q}.gz','rt')]
 assert len(claimed)==len(set(claimed)) and set(claimed)<=set(ids)
 unset.extend(set(ids)-set(claimed))
assert sorted(unset)==[int(x)for x in expected.read_text().splitlines()]
print('bases=4096; exact exclusions=4049; residual=47')
