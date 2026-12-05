from math import comb
p=[]
for k in (1,3):
 s=23-k
 opts=[]
 for a in range(1,s//2+1):
    b=s-a
    if b<=18 and comb(a-1,2)+comb(b-1,2)+a-1 >= (323-k)//2-14*k:
       opts.append([a,b])
 p.append(opts)
assert p==[[],[[2,18],[3,17]]]
assert 160-(comb(1,2)+comb(17,2)+1)>3+3
assert 160-(comb(2,2)+comb(16,2)+2)>16+6+3
print('Generalized-line triangle bounds verified')
