import gzip,json,sys
from pathlib import Path
from small_q9_cap15_o19_full import input as bases, exact_system

data=[json.loads(l) for l in gzip.decompress(Path(sys.argv[1]).read_bytes()).decode().splitlines()]
n=0
for n,(_,R,p) in enumerate(bases(),1):
    A,b,e,m,_=exact_system(R,p)
    k,values=data[n-1];Y=dict(values)
    assert k==n-1 and len(Y)==len(values)
    assert all(type(i) is int and type(x) is int and 0<=i<len(b) and (i<e or x>=0) for i,x in Y.items())
    assert sum(b[i]*x for i,x in Y.items())<0
    assert all(sum(A[i][j]*x for i,x in Y.items())>=0 for j in range(m))
assert n==32==len(data)
projects=[]
for q in range(5,9):
 for w in (0,2,3,4):
  for u in range(5):
   g=12*w+13*u
   if g+q<=54 and (111+q-2*g)%11==0 and 11+g-2*q>=0:
    projects.append((q,g,11+g-2*q))
assert sorted(projects)==[(5,36,37),(7,26,23),(7,37,34)]
assert 26+66>85 and 13+13+44+7+(34+2)//3>85 and 13+13+44+17>85
assert 37-30<9
print('32 ordinary-base certificates and final population and rank arithmetic verified')
