from itertools import combinations,combinations_with_replacement
from collections import Counter
import sys
def dot(a,b):return sum(x*y for x,y in zip(a,b))//4
k=int(sys.argv[1]);m=28-k;t=(477-k)//2
base=f"order210-final-k{k}-e8"
u=(2,2,0,0,0,0,0,0)
R=[tuple((a+s*b)//2 for a,b in zip(u,map(int,l.split()))) for l in open(base+'-direction.in').read().splitlines()[:28] for s in (1,-1)]
A=[[dot(x,y) for y in R] for x in R]
case_count=0;passed_high=0;passed_masks=0;solutions=[]
for ln in open(base+'-masks.out'):
 idx,mask=map(int,ln.split());case_count+=1
 I=[j for j in range(56) if mask>>j&1]
 assert len(I)==m
 H=[sum(1<<j for j,y in enumerate(I) if A[x][y]==1) for x in I]
 e=sum(v.bit_count() for v in H)//2
 highload=[19-v.bit_count() for v in H]
 if sum(max(0,v-k) for v in highload)>55-3*k:continue
 pairs=[(i,j,(19 if H[i]>>j&1 else 14)-1-(H[i]&H[j]).bit_count()) for i,j in combinations(range(m),2)]
 if any(c<0 for i,j,c in pairs):continue
 passed_high+=1
 Q=[]
 for pair in range(28):
  if (mask>>(2*pair))&3:continue
  for p in (2*pair,2*pair+1):
   bits=sum(1<<j for j,x in enumerate(I) if A[p][x]==1)
   if bits.bit_count()<=15:Q.append((p,bits,bits.bit_count()))
 for C in combinations_with_replacement(range(len(Q)),k):
  if max(Counter(C).values())>2:continue
  P=[Q[q][0] for q in C];B=[Q[q][1] for q in C];ns=[Q[q][2] for q in C]
  c=sum(ns);need=t-e-c
  if not 0<=need<=k*(k-1)//2 or c+2*need>15*k:continue
  if any(sum(b>>j&1 for b in B)>cap for j,cap in enumerate(highload)):continue
  if any(sum((b>>i&1) and (b>>j&1) for b in B)>cap for i,j,cap in pairs):continue
  passed_masks+=1
  U=[0]*k; groups=[];sgns=[]
  def extend(i,l):
   if i==k:return l==need
   for g in range(max(groups,default=-1)+2):
    for s in (1,-1) if g in groups else (1,):
     edge=0;good=True
     for j in range(i):
      x=A[P[i]][P[j]]+(s*sgns[j] if groups[j]==g else 0)
      if x not in (0,1):good=False;break
      if x:
       if ns[j]+U[j].bit_count()>=15:good=False;break
       edge|=1<<j
     if not good or ns[i]+edge.bit_count()>15 or l+edge.bit_count()>need:continue
     for j in range(i):
      x=edge>>j&1
      if 1+(B[i]&B[j]).bit_count()+(edge&U[j]).bit_count()>9+3*x:good=False;break
     if not good:continue
     for j,q in combinations((j for j in range(i) if edge>>j&1),2):
      if 2+(B[j]&B[q]).bit_count()+(U[j]&U[q]).bit_count()>9+3*(U[j]>>q&1):good=False;break
     if not good:continue
     for j in range(i):
      if edge>>j&1:U[j]|=1<<i
     U[i]=edge;groups.append(g);sgns.append(s)
     if extend(i+1,l+edge.bit_count()):return True
     groups.pop();sgns.pop();U[i]=0
     for j in range(i):
      if edge>>j&1:U[j]^=1<<i
   return False
  if extend(0,0):
   solutions.append((idx,mask,P,U.copy()));break
print(k,case_count,passed_high,passed_masks,len(solutions))
for line in solutions[:20]:print(line)
