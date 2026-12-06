from pathlib import Path
from collections import Counter
import ast,json,sys
from next1960_projection_system import A,E,P,rhs
F=json.loads(Path(sys.argv[1]).read_text())
assert len(F)==14
Q=[]
for Y in F:
    assert len(dict(Y))==len(Y)
    assert all(type(i)is int and type(y)is int and 0<=i<len(A) and (i<E or y>=0)for i,y in Y)
    assert all(sum(A[i][j]*y for i,y in Y)>=0 for j in range(len(P)))
    Q.append(Y)
N=T=C=0;U=Counter()
with open(sys.argv[3],'w') as rest:
 for l in open(sys.argv[2]):
    a,b,*_=ast.literal_eval(l);a,b=dict(a),dict(b)
    N+=1
    if a=={14:48,16:22,18:52} and max(b)<=23:
        T+=1;R=rhs(b)
        if any(sum(R[i]*y for i,y in Y)<0 for Y in Q):
            C+=1;continue
    U[a.get(20,0)]+=1
    rest.write(l)
print(N,T,C,N-C,sorted(U.items()))
