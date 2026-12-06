from math import comb

MIN_HIGH = 16-8
assert MIN_HIGH==8 and MIN_HIGH>6
MAX_HOST=9+2
assert MAX_HOST==11
R=[]
for a in range(1,MAX_HOST+1):
    for b in range(a,MAX_HOST+1):
        k=18-a-b
        if not 0<=k<=8 or k%2:
            continue
        for c in range(a):
            high=comb(a-1,2)+comb(b-1,2)+c
            if 2*high+13*k>=128:
                R.append((a,b,c,k))
assert R
for row in R:
    print(*row)
