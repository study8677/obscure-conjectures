for h in range(12,15):
    assert h+8*14+6<=134
assert 11+8*14+11<=134
for q in range(1,9):
    upper=10*q+9*(11-q)+4*min(8,14-q)
    if upper>=136:
        assert q in (5,6)
        W=136-(99+q)
        assert 2*W-36-4*(11-q)>0
assert 67+73+80<221
for p in range(6):
    assert 23+60-(7-p)==76+p
    # the sharper projected-low cap uses E(P) <= 20, not 23
    assert 20+60-(7-p)==73+p
print('Rank 15 with one mode has order <=67.')
print('Rank 16 with p<=5 has order <=73+p.')
print('The ranks 15,15,16 are excluded if one rank-15 component has one mode.')
