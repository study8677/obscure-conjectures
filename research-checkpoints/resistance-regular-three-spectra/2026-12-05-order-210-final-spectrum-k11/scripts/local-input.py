from pathlib import Path
import sys
name=sys.argv[1];m=int(sys.argv[2])
def dot(a,b):return sum(x*y for x,y in zip(a,b))//4
u=(2,2,0,0,0,0,0,0)
lines=Path(name+'-direction.in').read_text().splitlines()
R=[tuple((a+s*b)//2 for a,b in zip(u,map(int,l.split()))) for l in lines[:28] for s in (1,-1)]
A=[[dot(x,y) for y in R] for x in R]
masks=Path(name+'-orbits.out').read_text().splitlines()
print(len(masks))
for line in masks:
 idx,mask=map(int,line.split())
 I=[j for j in range(56) if mask>>j&1]
 assert len(I)==m
 H=[sum(1<<j for j,y in enumerate(I) if A[x][y]==1) for x in I]
 Q=[]
 for pair in range(28):
  if (mask>>(2*pair))&3:continue
  for p in (2*pair,2*pair+1):
   bits=sum(1<<j for j,x in enumerate(I) if A[p][x]==1)
   if bits.bit_count()<=15:Q.append((p,bits))
 print(idx,mask,1,m,len(Q),1,0)
 print(*H);print(*[0]*m)
 for _,x in Q:print((1<<m)-1,x,1)
 for p,_ in Q:print(*(A[p][q] for q,_ in Q))
