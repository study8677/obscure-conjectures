"""Independent arithmetic checks for the rank-16 half-integral argument."""
assert [(t, t*(6-t)) for t in (2,3)] == [(2,8),(3,9)]
assert max(r*s for r in range(4) for s in range(4-r)) == 2
assert 2*8-2 == 14
print("two additional half lows force >=14 missing cross edges")
assert 80-69 == 11
assert 13-5 == 8
assert 10-(13-5) == 2
assert (27+1)//2-9 == 5
assert all(2*k-k*(k-1) < 0 for k in range(4,104))
assert 6*2 == 12 > 11
print("at most 11 missing edges impossible; rank-16 cap 68")
