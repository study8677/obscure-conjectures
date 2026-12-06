from itertools import product
from collections import Counter

def comps(n,k):
 if not k:
    if not n:yield ()
    return
 for j in range(n+1):
    for r in comps(n-j,k-1):yield (j,)+r

pure={(2,9),(3,8),(4,7),(5,6),(1,8),(2,7),(3,6),(4,5)}
def cases(J):
 out=set()
 for p in range(1,(J-1)//2+1):
  q=J-2*p; room=11-J+p
  for u in range(1,room+1):
   for v in range(room-u+1):
    for H in comps(q,u):
     for t in range(room-u-v+1):
      for P in comps(t,u):
       for mask in range(1<<(u*v)):
        U=tuple(sum(1<<j for j in range(u)if mask>>(i*u+j)&1)for i in range(v))
        if U!=tuple(sorted(U)):continue
        W=tuple(H[j]+2*P[j]+sum((m>>j)&1 for m in U)for j in range(u))
        if any(w==0 or w>11 or w%2==0 or (p>0 and w!=9)for w,p in zip(W,P)):continue
        if any(m.bit_count()%2 or m.bit_count()==0 for m in U):continue
        if any(H[j] and not (P[j]==0 and (2,W[j]) in pure or P[j]>0 and W[j]==9)for j in range(u)):continue
        if any((m>>j)&1 and not (P[j]==0 and tuple(sorted((m.bit_count(),W[j]))) in pure or P[j]>0 and W[j]==9 and m.bit_count()==2)for j in range(u)for m in U):continue
        seen=sum(1<<j for j in range(u)if H[j])
        while True:
          new=seen
          for m in U:
           if m&seen:new|=m
          if new==seen:break
          seen=new
        if seen!=(1<<u)-1:continue
        out.add((p,H,P,U))
 return sorted(out)
