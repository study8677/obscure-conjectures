from json import load
from sys import argv
records=load(open(argv[1]))
assert sorted(records)==['1','2','3']
def dot(x,y):return sum(a*b for a,b in zip(x,y))
for t in (1,2,3):
 l=11-t
 cols=[]
 for u in range(l+1):
  for v in range(t+1):
   r=u+v
   if r in (5,6,7):continue
   for x in range(r-2 if r<11 else 4,10):
    cols.append((1,0,u,v,u*(u-1),v*(v-1),u*v,0,u*x,r*x,x,x*x))
 for r in (0,1):
  for x in range(-2 if r==0 else -1,13 if r==0 else 11):
   cols.append((0,1,0,0,0,0,0,r,0,r*x,x,x*x))
 b=(196,108,18*l,16*t,10*l*(l-1),10*t*(t-1),10*l*t,2*t,156*l,1716,-132,3216)
 w=records[str(t)]
 assert len(w)==12 and all(type(z) is int for z in w)
 assert min(dot(w,c)for c in cols)>=0 and dot(w,b)<0
 print(f'weight-three ports {t}; {len(cols)} allowed columns; separator target {dot(w,b)}')
print('the eleven-high host has only pendant ports')
