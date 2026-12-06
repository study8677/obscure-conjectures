degrees=[D for D in range(6,13,2) if 3+2*(26-D)<=42]
assert degrees==[8,10,12]
for p in range(1,5):
 r=10-2*p
 extra=12-(1+p+r)
 assert extra==p+1 and r+2*(extra-1)==10
 assert r+2+2*(extra-2)==10<2*8
 opts=[(a,o) for a in range(p+1) for o in range(p+1-a) if 2*a+o==8-r]
 assert opts==([(p-2,2)] if p>=2 else [])+[(p-1,0)]
 assert r%2==0 and (2*p)%2==0
 assert 2+r+p+(p-1)==11 and 28-2-2>20
 print(f'p={p}, ports={r}, other attachment pairs={p-1}, total axes=11')
