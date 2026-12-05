from math import comb
def eligible(k):
    out=[]
    for a in range(1,13):
        b=24-k-a
        if a<=b<=17:
            t=comb(a-1,2)+comb(b-1,2)+a-1
            if t>=150-k//2-12*k:out.append((a,b,t))
    return out
assert eligible(0)==[]
assert eligible(2)==[(5,17,130)]
assert eligible(4)==[(3,17,123),(4,16,111),(5,15,101)]
assert 149-130>2*(4+1)
assert 148-123>4*2+6
assert 148-111>15+4*3+6
assert 148-(6+91)>14*2+4*4+6
assert 150-14//2==143 and 8*15+14*12-2*143==2
assert 15-2>4+4
print("exact generalized-line triangle bounds verified")
