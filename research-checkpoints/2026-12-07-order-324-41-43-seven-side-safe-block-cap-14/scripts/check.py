"""Replay the exact triangle-count contradictions for the two safe-site caps."""
from pathlib import Path
from math import comb
import json
out=[]
for q,d in ((18,1),(15,2)):
    g=(q*d+6)//7
    assert g>=2
    own=8
    cross=q-1
    outside=43-own-cross
    assert outside>=0 and 43//q<=2
    # A cross-block active low with r=2 has at most this many neighbors outside all blocks.
    allowance=41-(5+2*q)
    assert 0<=allowance<=outside
    misses=[]
    for t in range(cross+1):
        missing=own*cross-t+(own-1)*outside+t*(outside-allowance)
        misses.append(missing)
    high=d+g-2
    mx=comb(43,2)-min(misses);mn=640+high
    assert mx<mn
    out.append({'chosen_sites':q,'min_degree':d,'max_triangles':mx,'min_high_neighbors':high,'min_triangles':mn})
assert out==json.loads((Path(__file__).resolve().parents[1]/'certificates/bounds.json').read_text())
for item in out:print(item)
print('PASS: at most 17 safe sites in total and at most 14 with host degree at least 2')
