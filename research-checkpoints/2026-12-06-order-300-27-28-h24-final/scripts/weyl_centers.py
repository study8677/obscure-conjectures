from collections import deque
from centers import roots,ctr
R=roots()
def d(x,y):return sum(a*b for a,b in zip(x,y))
def key(w):
 q=tuple(sorted(map(abs,w)))
 if q[0] and sum(y<0 for y in w)%2:return q[:-1]+(-q[-1],)
 return q
U=set(ctr()); C=[]
while U:
 w=min(U,key=lambda v:(d(v,v),v));C.append(w);U.remove(w);Q=deque([w])
 while Q:
  x=Q.popleft()
  for r in R:
   s=d(x,r);assert s%4==0
   y=key(tuple(a-(s//4)*b for a,b in zip(x,r)))
   if y in U:U.remove(y);Q.append(y)
if __name__=='__main__':
 print(len(C))
 for w in C:
  S=[v for v in R if d(v,w)==4]
  print(d(w,w),len(S),max((sum(d(x,y)==4 for y in S)for x in S),default=0),*w)
