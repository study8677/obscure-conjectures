import json,sys
from e7_modes import model
def dot(v,w):return sum(a*b for a,b in zip(v,w))
gen=sys.argv[1]=='generate'
if gen:
 import numpy as np
 from scipy.optimize import linprog
else:
 cert=iter(open(sys.argv[2]))
count=0; opened=[]
for line in sys.stdin:
 k,C=map(int,line.split());A,B,V,M=model(k,C);n=len(V)
 # Search via floating point only when generating; replay checks integers.
 if gen:
  if not n:Y=[0]*len(B)+[-1];assert k>0
  else:
   sol=linprog([*B,k],A_ub=-np.array([*A,[1]*n]).T,b_ub=np.zeros(n),bounds=[(0,1)]*len(B)+[(-1,1)],method='highs')
   assert sol.success
   if sol.fun>=-1e-9:
    print(json.dumps([k,C,None],separators=(',',':')));opened.append((k,C));continue
   Y=[round(float(a)*100000) for a in sol.x]
   Y[-1]+=max(0,max(-dot(Y,v) for v in zip(*A,[1]*n)))
  print(json.dumps([k,C,Y],separators=(',',':')))
 else:
  j,F,Y=json.loads(next(cert))
  assert (k,C)==(j,F)
  if Y is None:opened.append((k,C));continue
 assert len(Y)==len(B)+1 and all(type(t) is int for t in Y)
 assert min(Y[:-1])>=0 and dot(Y,[*B,k])<0
 assert all(dot(Y,v)>=0 for v in zip(*A,[1]*n))
 count+=1
if not gen:assert next(cert,None) is None
print(f'exact E7 stars excluded: {count}; left: {len(opened)}',file=sys.stderr)
for k,C in opened:print('OPEN',k,C,file=sys.stderr)
