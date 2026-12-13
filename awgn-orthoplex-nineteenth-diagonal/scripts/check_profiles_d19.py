#!/usr/bin/env python3
"""Replay integer budgets and residual profiles, not their geometric closure."""
from itertools import combinations_with_replacement, product
import json

def counts(z, delta):
    m=2*z-delta
    rows=[]
    for singular,regular,excess in product(range(m+1),repeat=3):
        if 2*singular+regular+excess!=m or m-singular>z:
            continue
        if regular==0 and m-singular==z and z+1<=m:
            continue
        rows.append((singular,regular,excess,m-singular))
    return rows

def triples(z):
    return [(h,a,b,q) for a,b,q in product(range(z),repeat=3)
            if a+b<z and 2<=q<=a for h in [a+b+q]]

for z in range(3,31):
    assert counts(z,0)==[]
    assert counts(z,1)==[(z-1,1,0,z)]
    target=sorted([(z-1,0,0,z-1),(z-2,1,1,z),(z-2,2,0,z)])
    assert sorted(counts(z,2))==target
    top=[x for x in triples(z) if x[0]>=2*z-3]
    expect=[(2*z-2,z-1,0,z-1),
            (2*z-3,z-1,0,z-2),
            (2*z-3,z-2,1,z-2)]
    # For z=3 the two h=3 shapes have q=1, outside the multi-cover fixture.
    assert set(top)=={x for x in expect if x[3]>=2}

budgets=[(d,e,b) for d,e,b in product(range(20),repeat=3) if 2*d+e+b==19]
assert len(budgets)==110 and max(d for d,_,_ in budgets)==9
assert {(e,b) for d,e,b in budgets if d==9}=={(0,1),(1,0)}
assert {19-b for d,_,b in budgets if d>=2 and b>0}==set(range(4,19))
rows=triples(9)
# Independent re-derivation by enumerating the positively sized tail
# groups directly. This counts shapes, not geometric realizability.
group_shapes = set()
for q in range(2,9):
    for tails in combinations_with_replacement(range(1,9),q):
        a=sum(tails)
        for b in range(9):
            if a+b<9:
                group_shapes.add((sum(k+1 for k in tails)+b,a,b,q))
assert group_shapes==set(rows)
assert sorted(x for x in rows if x[0]==14)==[(14,6,2,6),(14,7,0,7),(14,7,1,6),(14,8,0,6)]
print(json.dumps(dict(original_gap19_budgets=len(budgets),rank9_unsaturated_profiles=len(rows),
  height_histogram={h:sum(x[0]==h for x in rows) for h in sorted({x[0] for x in rows})},
  high_shapes=sorted(x for x in rows if x[0]>=15),
  heavy_head_17_shapes=counts(9,1),heavy_head_16_shapes=counts(9,2)),sort_keys=True))
# Exact enumeration via two independently constructed sets.  This
# alone is not a mathematical certificate of any terminal branch.
print(json.dumps(dict(census=[dict(height=h,tails=a,raw=b,covers=q)
                             for h,a,b,q in sorted(rows)]),sort_keys=True))
