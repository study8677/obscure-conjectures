import importlib, json, sys
from collections import Counter
from pathlib import Path

mode = int(sys.argv[1])
mod = importlib.import_module('small-final-q'+str(mode))
data={}
for l in Path(sys.argv[2]).read_text().splitlines():
    if not l.startswith('['):continue
    i,Y=json.loads(l)
    assert i not in data
    data[i]=Y
remain=Counter()
for i,(_,R,p) in enumerate(mod.input()):
    if i not in data:
        assert not p and len(R[0]) in range(5,9) and all(sum(r[j]for r in R)==4 for j in range(len(R[0]))),(i,len(R),len(R[0]),p)
        remain[len(R)]+=1
        continue
    Y=data.pop(i)
    A,b,e,n,_=mod.exact_system(R,p)
    assert len(dict(Y))==len(Y)
    assert all(type(j)is int and type(x)is int and 0<=j<len(b) and (j<e or x>=0)for j,x in Y)
    rhs=sum(b[j]*x for j,x in Y)
    assert rhs<0 and all(sum(A[j][k]*x for j,x in Y)>=0 for k in range(n))
assert not data
print(mode,i+1,sorted(remain.items()))
