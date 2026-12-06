from itertools import product
assert 112-36*3==4 and 10-4+1==7>6
assert 25**2<=28*24<26**2
assert 6**2<=2*24<7**2
good=[]
for y in product(range(19,26),repeat=4):
    x=(25,*y)
    if 136*sum(q*q for q in x)-27*sum(x)**2==136*24:
        good.append(x)
assert not good
rows=[(a,b,7*a+11*b) for a in range(9) for b in range(6) if a+b>=5 and 7*a+11*b<=60 and (7*a+11*b)%5==0]
assert rows==[(0,5,55),(4,2,50),(5,0,35),(7,1,60)]
assert all(0<60-m<11 or (a>0 and b<2) for a,b,m in rows)
print('no weight-six host; weight-five hosts adjacent to weight seven require at least two weight elevens')
print('no component with all smaller hosts of weight five')
