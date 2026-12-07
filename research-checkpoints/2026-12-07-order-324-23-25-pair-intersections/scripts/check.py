from itertools import combinations_with_replacement

def f(d):
    return (d-9)*(d-23)

rows=[]
for n in range(3):
    for a in range(5,21-(n==1)):
        b=a+(n==1)
        for c in range(5,a+1):
            base=f(a)+f(b)+a+b-2*c-28*n
            lo=base+(0 if n==0 else 2*(2*c-b) if n==1 else 2*(4*c-a-b)-2)
            hi=base+(0 if n==0 else 2*a if n==1 else 2*(a+b))
            if lo<=0<=hi:
                rows.append((a,b,c,n))
assert rows == [(9,9,9,0), *((8,9,c,1) for c in (5,6,7)), *((8,8,c,2) for c in (5,6,7))]
print(rows)
four=[]
for plus in range(3):
    for minus in range(plus+1):
        for a in range(4,21):
            b=a+plus-minus
            if b>20:
                continue
            base=(f(a)+f(b)+a+b-8-28*(plus+minus)
                  +plus*(plus-1)+minus*(minus-1))
            lo=base+2*(plus*(8-b)+minus*(8-a))-2*plus*minus
            hi=base+2*(plus*min(a,12)+minus*min(b,12))
            if lo<=0<=hi:
                four.append((a,b,plus,minus))
assert four==[(8,9,1,0),(8,8,1,1),(7,9,2,0),(7,8,2,1),(7,7,2,2)]
print(four)
caps=[]
for r in (13,14,15):
    w=r-11
    def total(q):
        return 99+q+w*(w-1+min(3,11-q))
    caps.append(max(map(total,range(1,9))))
    assert max(h+(r-1)*(r+3-h) for h in range(11,r)) < {13:116,14:124,15:130}[r]
assert caps == [115,122,131]
print(caps)
p13=[p for n in (2,3) for p in combinations_with_replacement(range(4,7),n) if sum(p)==13]
p12=[p for n in (2,3,4) for p in combinations_with_replacement(range(3,7),n) if sum(p)==12 and sum(s*(s-3) for s in p)>=18]
assert p13==[(4,4,5)] and sorted(p12)==[(3,3,6),(6,6)]
print(p13,sorted(p12))
