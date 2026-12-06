from sys import argv
from json import load
w=load(open(argv[1]))['separator']
assert len(w)==8 and all(type(x) is int for x in w)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
assert 18*9+120-276==6 and 16*9+20+120-276==8
assert 7*(48-2)<(2*9)**2
def feat(is_low,r,x):
 return [int(is_low),int(not is_low),int(is_low)*r,int(is_low)*r*r,int(not is_low)*r,r*x,x,x*x]
rows=[feat(True,r,x)for r in (0,1,2,3,4,8,9,10,11)for x in range(r-2 if r<11 else 4,10)]
rows += [feat(False,r,x)for r in (0,1)for x in range(-2 if r==0 else -1,13 if r==0 else 11)]
assert min(dot(w,r)for r in rows)==0
b=lambda t:[196,108,198-2*t,1298-2*t,2*t,1716,-132,3216]
assert dot(w,b(4))==-210 and dot(w,b(5))-dot(w,b(4))==-262
for t in range(4,12):assert dot(w,b(t))<0
print(f'{len(rows)} allowed features, minimum separator pairing 0')
print('target at t=4: -210; increment: -262; at most three weight-three ports')
