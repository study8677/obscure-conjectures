from pathlib import Path
import json
from itertools import product
from model import case
def dot(a,b):return sum(x*y for x,y in zip(a,b))
p=Path(__file__).resolve().parents[1]/'certificates'/'weights.json'
cert=json.loads(p.read_text())
expected={(38,4,32,40,72):22,(46,4,40,48,60):17,(50,8,40,52,84):21,(58,4,52,60,108):36}
seen=set()
for row,num in expected.items():
 h,a,b,c,H=row
 print(f'row {h-1}/{h} roots {a},{b},{c}')
 count=0
 for A in range(1,4):
  for B in range(max(A,2),H//A+1):
   key=f'{h},{A},{B}'
   if key not in cert:continue
   m,E,e,G,g,n=case(*row,A,B)
   entry=cert[key]
   u=[entry['u']]
   w=dict(entry['v'])
   assert len(w)==len(entry['v']) and set(w)<=set(n)
   v=[w.get(q,0) for q in n]
   assert all(type(x) is int for x in u+v) and min(v)>=0
   z=[dot(u,[r[i] for r in E])+dot(v,[r[i] for r in G]) for i in range(len(m))]
   margin=sum(min(0,q)*row[-1] for q,row in zip(z,m))-dot(u,e)-dot(v,g)
   assert margin>0
   print(f'  K{A},{B} excluded: exact margin {margin}')
   seen.add(key);count+=1
 assert count==num
for h,start,end in [(38,9,19),(46,9,19),(58,10,36)]:
 assert all(f'{h},3,{B}' in seen for B in range(start,end+1,2))
assert seen==set(cert) and len(seen)==96
print('96 exact complete-base exclusions; no complete base with smaller part three in rows 37/38, 45/46, or 57/58 least-root-four')
