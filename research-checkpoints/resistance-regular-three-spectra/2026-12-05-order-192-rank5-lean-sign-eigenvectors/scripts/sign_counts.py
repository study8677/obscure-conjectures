"""Independent exact finite population fixtures for neighbor labels."""
def populations(n):
    for a in range(n+1):
        for b in range(n-a+1):
            for z in range(n-a-b+1):
                for c in range(n-a-b-z+1):
                    yield (a,b,z,c,n-a-b-z-c)

tot=plateau=extreme=0
for n in range(23):
    for a,b,z,c,d in populations(n):
        val=-2*a-b+c+2*d
        if d==0:
            assert val<=c
        assert val<=n+d
        assert 4*a<=2*n-val
        if n==21 and val==34:
            assert a<=2
            plateau+=1
        if n in (21,22) and val==2*(n-4):
            assert d>=n-8
            extreme+=1
        tot+=1
assert plateau>0 and extreme>0
print(f'{tot:,} label-count tuples, {plateau} plateau cases, {extreme} extreme-neighbor cases.')

rows=0
for common in range(23):
    for correction in range(5):
        for adjacent in (False, True):
            if common-2-int(adjacent)*correction==-4:
                assert adjacent
                rows+=1
print(f"{rows} negative-four row-formula fixtures.")
