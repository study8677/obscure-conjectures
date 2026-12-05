#!/usr/bin/env python3
import json
from math import comb
from pathlib import Path
def calc():
    rows=[]
    for l in range(11):
        for a in range(1,25):
            b=32-l-a
            if not 1<=b<=a: continue
            t=comb(a-1,2)+comb(b-1,2)+comb(l,2)+(a-1)*min(l,24-a)+(b-1)*min(l,24-b)
            if t>=309-l:rows.append([l,a,b,t])
    assert min(r[0] for r in rows)==5
    assert max(r[1] for r in rows)==20
    assert min(r[2] for r in rows)==2
    return rows
if __name__=='__main__':
    import sys
    p=Path(__file__).resolve().parents[1]/'certificates'/'bipartite-neighbor-bound.json'
    r=calc()
    if sys.argv[1:]==['--emit']: print(json.dumps(r,separators=(',',':')))
    else:
        if json.loads(p.read_text())!=r:raise SystemExit('certificate mismatch')
        print('Bipartite base: l in 5..10, base degrees in 2..20;',len(r),
              'pairs with a>=b pass this necessary test.')
