from fractions import Fraction as F
assert F(153,26)+F(172-112,45)>F(36,5)
for s in range(17,37):
    t=9;v=s+t
    for n in range(113,173):
        if F(s*t,v)+F(172-n,45)>F(36,5):
            continue
        assert n>3*s+(t-3)
        signed_min=9*s+36*t-2*n
        assert signed_min>0
        lower=(1-F(4,v))*signed_min
        upper=187-2*n+9*v
        assert lower>upper
print('Every size-nine profile violates the host trace bound; smaller side at most eight.')
