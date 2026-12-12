#!/usr/bin/env python3
"""Check fixed small-family certificates against independent edge incidence."""
import json
from pathlib import Path
def check(t, hubs, tri, pairs, expected):
    all_labels=hubs+tri+[v for pair in pairs for v in pair]
    assert sorted(all_labels)==list(range(1,6*t+7))
    assert len(pairs)==3*t
    ws=hubs[:]
    for value,(u,v) in zip(tri,((0,1),(0,2),(1,2))):
        ws[u]+=value; ws[v]+=value
    for h in range(3):
        ws[h]+=sum(e for e,_ in pairs[h*t:(h+1)*t])
    assert len(set(ws))==3
    wl=[a+b for a,b in pairs]
    if t: assert all(w!=ws[i//t] for i,w in enumerate(wl))
    assert sorted(set(ws+wl))==expected
    print(t, ws, wl, len(expected))

    return ws, wl

def main():
    path=Path(__file__).resolve().parent.parent/'certificates'/'small-witnesses.json'
    fixtures=json.loads(path.read_text())
    if [f['t'] for f in fixtures] != [0,1,2,3]:
        raise AssertionError('fixture scope')
    for f in fixtures:
        w,l=check(f['t'],f['hubs'],f['triangle_edges'],f['pendants'],f['expected_weights'])
        assert w==f['hub_weights'] and l==f['leaf_weights']
    print('All four small-family certificates reproduced independently.')

if __name__=='__main__': main()
