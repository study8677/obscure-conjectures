from math import comb

def coefficient(n,j,d):
    return sum((-1)**i*comb(d,i)*comb(n-d,j-i)
               for i in range(j+1) if i<=d and j-i<=n-d)

rows=[[coefficient(11,j,d) for d in (0,4,6)] for j in (2,3)]
assert rows==[[55,-1,-5],[165,-11,5]]
witness=[4*a+b for a,b in zip(*rows,strict=True)]
assert witness==[385,-15,-15]
hmin=9*4-8
assert hmin==28 and 15*(hmin-1)>385
assert 1+385//15==26
print(rows,witness,hmin,1+385//15)
