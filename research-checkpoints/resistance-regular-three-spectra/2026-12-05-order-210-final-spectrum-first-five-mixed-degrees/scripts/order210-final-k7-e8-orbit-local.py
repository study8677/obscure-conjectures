def dot(a,b):return sum(x*y for x,y in zip(a,b))
def adj(a,b):return dot(a,b)//4
u=(2,2,0,0,0,0,0,0)
lines=open('order210-final-k7-e8-direction.in').read().splitlines()
W=[tuple(map(int,s.split())) for s in lines[:28]]
V=[[(None)]+[tuple((x+sg*y)//2 for x,y in zip(u,w)) for sg in (1,-1)] for w in W]
for row in V:
 for v in row[1:]:assert dot(v,v)==8 and dot(v,u)==4
out=[]
for line in open('order210-final-k7-e8-orbits.out'):
 idx,mask=map(int,line.split())
 codes=[(mask>>(2*j))&3 for j in range(28)]
 high=[V[j][x] for j,x in enumerate(codes) if x]
 assert len(high)==21
 adjm=[sum(1<<j for j,w in enumerate(high) if adj(v,w)==1) for v in high]
 assert all(adj(v,w)>=0 for v in high for w in high)
 low=[v for j,x in enumerate(codes) if not x for v in V[j][1:]]
 assert all(adj(v,w) in (0,1) for v in low for w in high)
 one=[sum(1<<j for j,w in enumerate(high) if adj(v,w)==1) for v in low]
 # Mixed-edge cap includes all high neighbors. Drop forced low-mask sizes >15.
 keep=[j for j,l in enumerate(one) if l.bit_count()<=15]
 low=[low[j] for j in keep];one=[one[j] for j in keep]
 out.append((idx,mask,adjm,low,one))
print(len(out))
for idx,mask,adjm,low,one in out:
 print(idx,mask,1,21,len(low),1,0)
 print(*adjm)
 print(*[0]*21)
 for x in one:print((1<<21)-1,x,1)
 for v in low:print(*(adj(v,w) for w in low))
