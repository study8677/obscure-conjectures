from math import comb
n=324
a,b,c=4,36,45
h=43
u=h**3+2*h*h+41*h-(a+b+c)*(h*h+h)+(a*b+b*c+a*c)*h-a*b*c+(a*b*c)//n
assert u==1280
assert 5+2*33>41
assert 33*3>7*14 and 15+3-2==16
assert comb(43,2)-8*(33-1)==647<640+16
assert comb(43,2)-8*(34-1)==639<640
assert 9*36-152==172
print('At most 33 safe blocks; at most 32 with base degrees >=3.')
print('A degree-36 site would force 36 safe blocks, hence is impossible.')
