import ast,json,sys
from collections import Counter
from pathlib import Path
from next1956_projection_system import model1956,layouts,build,rhs
M=[]
for l in layouts:
 P,S=model1956(l);A,E,V,bs=build(P,S)
 if any((P,V)==(G[0],G[3])for G in M):continue
 M.append((P,A,E,V,bs))
assert [len(X[0])for X in M]==[46,51]
F=json.loads(Path(sys.argv[1]).read_text())
for (P,A,E,V,bs),group in zip(M,F,strict=True):
 for Y in group:
  assert len(dict(Y))==len(Y)
  assert all(type(i)is int and type(y)is int and 0<=i<len(A) and (i<E or y>=0)for i,y in Y)
  assert all(sum(A[i][j]*y for i,y in Y)>=0 for j in range(len(P)))
N=T=C=0;U=Counter()
with open(sys.argv[3],'w')as out:
 for s in open(sys.argv[2]):
  a,b,*_=ast.literal_eval(s);a,b=dict(a),dict(b);q=a.get(20,0);N+=1
  if a=={14:60,18:62} and max(b)<=23:
   T+=1;flag=True
   for (P,A,E,V,bs),forms in zip(M,F,strict=True):
    R=rhs(b,V,bs)
    if not any(sum(R[i]*y for i,y in Y)<0 for Y in forms):flag=False;break
   if flag:C+=1;continue
  U[q]+=1;out.write(s)
print(N,T,C,N-C,sorted(U.items()))
