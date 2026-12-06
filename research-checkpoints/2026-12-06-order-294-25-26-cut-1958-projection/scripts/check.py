from pathlib import Path
from collections import Counter
import ast,json,sys
from next1958_projection_system import model1958,build,rhs
P=model1958((2,3));assert P==model1958((5,)) and len(P)==102
A,E,V,bs=build(P)
F=json.loads(Path(sys.argv[1]).read_text())
assert len(F)==1 and len(F[0])==3
Q=F[0]
for Y in Q:
    assert len(dict(Y))==len(Y)
    assert all(type(i)is int and type(y)is int and 0<=i<len(A) and (i<E or y>=0)for i,y in Y)
    assert all(sum(A[i][j]*y for i,y in Y)>=0 for j in range(len(P)))
C=Counter();R=Counter();N=0
with open(sys.argv[3],'w') as v:
 for l in open(sys.argv[2]):
  if not l.startswith('(('):continue
  a,b,*_=ast.literal_eval(l);a,b=dict(a),dict(b);N+=1;q=a.get(20,0)
  if a=={14:60,16:11,18:39,20:12} and max(b)<=21:
   C[q]+=1
   B=rhs(b,V,bs)
   if any(sum(B[i]*y for i,y in Y)<0 for Y in Q):continue
  R[q]+=1;v.write(l)
print(N,sorted(C.items()),sum(R.values()),sorted(R.items()))
