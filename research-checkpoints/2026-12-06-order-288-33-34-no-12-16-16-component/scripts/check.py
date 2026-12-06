import json
from pathlib import Path
from system import system
J=(12,16,16)
L=((3,6),(5,6),(6,10))
A,b,R,M=system(J,L)
d=json.loads(Path('certificates/dual.json').read_text())
assert len({i for i,y in d})==len(d)
assert all(type(i) is int and type(y) is int and 0<=i<len(b) and (i<R or y>=0)for i,y in d)
val=sum(b[i]*y for i,y in d)
assert val<0
assert all(sum(A[i][k]*y for i,y in d)>=0 for k in range(M))
print('Component high vertices:',R)
print('Nonzero low support patterns:',M)
print('Exact dual right-side pairing:',val)
print('This component is impossible.')
