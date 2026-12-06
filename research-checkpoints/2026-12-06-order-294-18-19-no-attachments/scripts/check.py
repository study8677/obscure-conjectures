from pathlib import Path
import json
from cases import cases,pure
from population import build
from wedge import run
R=(294,18,19,(3,14,21),(11,61,221),236)
pairs={(a,b)for a in range(1,12)for b in range(a,12)if 21-a-b in (10,12)}
assert {(a,b)for k,a,b,u in run(R,pairs,True)}==pure
C=cases(11)
assert C==[(1,(9,),(0,),()),(2,(7,),(0,),()),(2,(7,),(1,),()),(3,(5,), (2,),()),(4,(3,),(3,),()),(5,(1,),(4,),())]
B=cases(9)
assert B==[(1,(7,),(0,),()),(1,(7,),(1,),()),(2,(5,),(2,),()),(3,(3,),(3,),()),(4,(1,),(4,),())]
print('Full attached host center 11:',C)
print('Full attached host center 9 when no 11 remains:',B)
assert 2*10==20 and 2*12-20==4 and 9>7
K={(p,11-2*p,r[0])for p,x,r,z in C if not r[0]}|{(p,9-2*p,r[0])for p,x,r,z in B}
D={}
for line in Path('certificates/dual.jsonl').read_text().splitlines():
 p,q,r,y=json.loads(line);key=(p,q,r)
 assert key not in D
 D[key]=y
assert set(D)==K
for p,q,r in sorted(K):
 A,b,R,M=build(p,q,r);d=D[p,q,r]
 assert len({i for i,y in d})==len(d)
 assert all(type(i) is int and type(y) is int and 0<=i<len(b) and (i<R or y>=0)for i,y in d)
 val=sum(b[i]*y for i,y in d)
 assert val<0 and all(sum(A[i][k]*y for i,y in d)>=0 for k in range(M))
 print('Two-center component',p,q,r,'profiles',M,'dual RHS',val)
print('No component with attached roots survives.')
