from fractions import Fraction as F
rows=[
 (288,33,34,4,28,36,6,108),
 (288,41,42,4,36,44,5,124),
 (288,45,46,6,38,48,4,48),
 (288,45,46,8,36,48,4,128),
]
for n,d,h,a,b,c,r,H in rows:
    assert c-d==3
    # Trace lower (c/2)B if B>=13 (also valid below 13 if all projections integral).
    coefficient=F(c,2)-(c-b)-F(b*c,4*n)
    assert coefficient>0
    ceiling=F((b-a)*r,coefficient)
    big=[B for B in range(13,1+2*H) if B<=ceiling]
    print((d,h,a,H),'integral-projection host bound',ceiling,'possible nonbipartite host counts above 12',big)
    assert big==([13,14,15] if d==33 else [])
