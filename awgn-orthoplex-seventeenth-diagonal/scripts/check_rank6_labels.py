#!/usr/bin/env python3
"""Check only integer accounting given the named rank-six geometric cuts."""
import json
from itertools import product
from pathlib import Path
import sys
cuts={
 'height-nine-no-raw':lambda h,q,b:h==9 and b==0,
 'one-raw-full-height':lambda h,q,b:b==1 and h==q+6,
 'raw-free-line':lambda h,q,b:b==0 and h==q+5,
 'small-two-cover-zero-raw':lambda h,q,b:h<=7 and q==2 and b==0,
 'small-two-cover-one-raw':lambda h,q,b:h<=7 and q==2 and b==1,
 'height-nine-four-cover-one-raw':lambda h,q,b:(h,q,b)==(9,4,1),
 'height-seven-three-cover-zero-raw':lambda h,q,b:(h,q,b)==(7,3,0),
 'height-eight-four-cover-zero-raw':lambda h,q,b:(h,q,b)==(8,4,0),
 'height-eight-three-cover-one-raw':lambda h,q,b:(h,q,b)==(8,3,1),
 'height-nine-three-cover-three-raw':lambda h,q,b:(h,q,b)==(9,3,3),
 'full-height-two-raw':lambda h,q,b:h==q+6 and b==2,
 'height-eight-three-cover-two-raw':lambda h,q,b:(h,q,b)==(8,3,2),
 'height-seven-three-cover-one-raw':lambda h,q,b:(h,q,b)==(7,3,1),
 'height-seven-two-cover-two-raw':lambda h,q,b:(h,q,b)==(7,2,2),
 'height-seven-two-cover-three-raw':lambda h,q,b:(h,q,b)==(7,2,3),
 'height-eight-two-cover':lambda h,q,b:h==8 and q==2,
}
candidates=[(h,q,b) for h,q,b in product(range(7,10),range(2,5),range(7))
            if h<=q+6 and 2*q+b<=h]
assert candidates
rows=[]
for h,q,b in candidates:
 rules=[s for s,f in cuts.items() if f(h,q,b)]
 assert rules,(h,q,b)
 rows.append({'h':h,'cover_count':q,'raw_count':b,'covering_integer_cuts':rules})
scope='finite rank-six integer checklist given geometric cuts; no geometric proof'
answer={'scope':scope,'covered':rows}
mode,path=sys.argv[1:]
p=Path(path)
if mode=='--write':p.write_text(json.dumps(answer,indent=2)+'\n')
elif mode!='--verify' or json.loads(p.read_text())!=answer:
 raise SystemExit('rank-six certificate mismatch')
print(f'PASS: {len(rows)} rank-six integer triples covered by the stated exclusions.')
