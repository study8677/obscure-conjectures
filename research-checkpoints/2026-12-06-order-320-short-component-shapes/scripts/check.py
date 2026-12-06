# Exact endpoint-size consequences after the spectral shape exclusions.
ROWS=[
    (38,40,28,26,29,0,(10,12,14)),
    (46,48,36,26,29,0,(10,12,14)),
    (50,52,36,37,35,0,(14,16)),
    (58,60,47,29,29,1,(11,13)),
]
for h,c,kmax,star_max,small_end,odd,blocked in ROWS:
    s=c-kmax
    if not odd:
        assert star_max<3*(s-3)
        assert small_end<4*(s-4) and small_end<3*(s-2)
        # A star has odd size. A nonstar with only degree-two smaller
        # vertices and two larger vertices would be K(2,B), B even.
        pairs=tuple(B for B in range(s-2,small_end//2+1) if B%2==0)
        assert pairs==blocked
        print(f'{h-1}/{h}: odd size at most {star_max} must be a star; no even size at most {small_end}; blocked K2 {blocked}')
    else:
        assert small_end<3*(s-3) and small_end<3*(s-2)
        pairs=tuple(B for B in range(s-2,small_end//2+1) if B%2==1)
        assert pairs==blocked
        print(f'{h-1}/{h}: any size at most {star_max} must be an even star; blocked K2 {blocked}')
