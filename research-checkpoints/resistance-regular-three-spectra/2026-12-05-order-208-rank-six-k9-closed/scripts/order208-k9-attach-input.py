from itertools import product
def dot(x,y):return sum(a*b for a,b in zip(x,y))
print(3)
for A in (6,7,8):
 O=17-2*A
 S=2+(A-1)+O
 Vec=[]
 def add(v,bits):
  q=dot(v,v)
  if q<=12:Vec.append((sum(1<<i for i,b in enumerate(bits) if b),v,12-q))
 for ordinary in product((0,1),repeat=O):
  for side in product((0,1),repeat=A-1):
   add([1,1]+[2*x-1 for x in side]+[2*x-1 for x in ordinary],
       list(ordinary)+[b for x in side for b in (x,1-x)])
  add([2,0]+[0]*(A-1)+[2*x-2 for x in ordinary],
      list(ordinary)+[1]*(2*(A-1)))
 Vec.sort()
 adj=[(1<<15)-1-(1<<j) for j in range(15)]
 for j in range(O,15,2):adj[j]^=1<<(j+1);adj[j+1]^=1<<j
 print("ATT",A,1,15,len(Vec),4,0)
 print(*adj);print(*[0]*15)
 for mask,v,r in Vec:print((1<<15)-1,mask,r)
 for mask,v,r in Vec:print(*(dot(v,w) for _,w,_ in Vec))
