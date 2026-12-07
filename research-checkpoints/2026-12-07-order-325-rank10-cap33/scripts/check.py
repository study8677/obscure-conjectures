#!/usr/bin/env python3
"""Replay the two cut screens and the singleton coordinate gaps."""
for m in (34,35):
    rows=[]
    for e in range(0,21,2):
        q=m-e
        if q>(18 if m==34 else 21):
            continue
        r,t=21-q,21-e
        cap=1+r//2+t//3+(min(1,r//2) if t==1 else r//2)
        cap-=1-cap%2
        assert cap<=5
        rows.append((e,q,cap))
    assert rows==({34:[(16,18,3),(18,16,5),(20,14,5)],
                   35:[(14,21,3),(16,19,3),(18,17,5),(20,15,5)]}[m])
    print(f"{m=} uncharged_order_and_half_caps={rows}")
charged=[(e,34-e) for e in range(0,15,2) if 34-e<=24]
assert charged==[(10,24),(12,22),(14,20)]
for M in (35,39):
    assert (M-5)//2-9-1>=5
    assert (M-5)//2-9+1>=7
    assert 1+20+2<M and 32<M and 31<M-3
    assert 2*(9+4)+1<M
print(f"{charged=}; charged_coordinate_gap=verified")
