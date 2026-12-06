degrees=[D for D in range(6,13,2) if 5+2*(26-D)<=42]
assert degrees==[8,10,12]
for p in range(2,6):
 r=12-2*p
 known=1+p+r
 extra=12-known
 assert extra==p-1 and r+2*(extra-1)==8
 assert r%2==0 and (2*p-2)%2==0
 print(f'attachment pairs {p}, ports {r}, extra axes {extra}, even high count')
print('partially attached weight twelve excluded')
