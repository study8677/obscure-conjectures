def pack(q):
 S=set()
 for u in range(7):
  for w in (0,2,3,4,5,6,7):
   g=13*u+12*w
   b=6+g-2*q;a=116+q-2*g
   if g+q<=88 and a>=0 and b>=0 and a%11==0:
    S.add((g,a,b,13*u+7*w-w//2))
 return sorted(S)
def ordinary_rank(n):
 r=[]
 for s in range(1+n//9):
  for j in (0,*range(2,1+n//8)):
   y=n-9*s-8*j
   if y>=0 and not y%10:
    r.append(9*s+5*j-j//2+6*(y//10))
 return min(r,default=1000)
assert pack(0)==[(36,44,42,20)]
assert 20+44+(42*9+15)//16>85
assert pack(7)==[]
assert pack(9)==[(13,99,1,13),(24,77,12,13)]
assert 13+77>85
assert pack(10)==[(52,22,38,52),(63,0,49,52)]
assert ordinary_rank(38)==30 and ordinary_rank(49)==32
assert min(rank+a+4+ordinary_rank(b) for g,a,b,rank in pack(10))>85
assert pack(12)==[]
assert 13 not in (7,9,10,12) and 13<2*7
assert pack(14)==[(65,0,43,65)]
assert all(g>28 for q in (15,16) for g,*_ in pack(q))
print('C1964 conditional packing replay passed')
