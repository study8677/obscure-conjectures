from math import comb
def demand(A,B,t):return 214-2*(comb(A-1,2)+comb(B-1,2)+t)
def budget(A,B,t,M):
 I=max(B-1+min(2,A-1-t),A-1+min(2,B-1-t))
 return 14*I+(12-I)*M-demand(A,B,t)
def maxdist(M,b):
 d={0:0} if b>=0 else {}
 for w in [2]*3+[1]*6+[0]:
  e={}
  for cost,v in d.items():
   for n in range(M+1):
    if cost+w*n<=b:
     key=cost+w*n
     e[key]=max(e.get(key,0),v+n*(M-n))
  d=e
 return max(d.values(),default=-1)
for A,B in [(5,9),(7,7)]:
 assert all(maxdist(M,budget(A,B,3,M))<4*comb(M,2) for M in range(15))
 print(f'{A}/{B} t=3: all half counts excluded by weighted distance')
for A,B in [(5,9),(7,7)]:
 assert all(budget(A,B,4,M)<(3*M-10 if M>=8 else max(0,2*M-2)) for M in range(15))
 print(f'{A}/{B} t=4: all half counts excluded by one-negative cap')
possible=[M for M in range(15) if budget(7,7,6,M)>=2*max(0,M-2)]
assert possible==[14] and budget(7,7,6,14)==26 and 2*6<13
print('7/7 t=6: only 14 half lows possible, but thirteen one-negative masks exceed capacity twelve')
assert demand(4,10,3)==130 and 2*20+19-3-14==42
for M in range(15):
 b=7*M-60
 states={0:0} if b>=0 else {}
 for w in [1]*6+[0]:
  nxt={}
  for cost,v in states.items():
   for n in range(M+1):
    key=cost+w*n
    if key<=b:
     nxt[key]=max(nxt.get(key,0),v+n*(M-n))
  states=nxt
 assert max(states.values(),default=-1)<4*comb(M,2)
print('4/10 t=3: saturated neighbors fix the shared signs; all half counts excluded')
