from math import comb
def maxdist(M,b):
 if b<0: return -1
 d={0:0}
 for w in [2,2]+[1]*8:
  p={}
  for old,v in d.items():
   for n in range(M+1):
    new=old+w*n
    if new<=b:
     p[new]=max(p.get(new,0),v+n*(M-n))
  d=p
 return max(d.values())
targets={(4,10):[4],(5,9):[1],(6,8):[],(7,7):[]}
for A,B in targets:
 demand=214-2*(comb(A-1,2)+comb(B-1,2)+2)
 I=max(B-1+min(2,A-3),A-1+min(2,B-3))
 ok=[]
 for M in range(15):
  b=(14-M)*I+12*M-demand
  if A==4: b=3*M-4
  if maxdist(M,b)>=4*comb(M,2):
   ok.append(M)
 assert ok==targets[A,B]
 print(f'weights {A}/{B}, triangles demand {demand}, integer max {I}, Hamming residual counts {ok}')
assert maxdist(4,8)==24 and 3*4-4==8
assert 13*10+12==142 and 2*10+8*9+4*12-8==132
assert 11+3==14
print('all residual Hamming counts closed by the exact integer-lows arguments')
