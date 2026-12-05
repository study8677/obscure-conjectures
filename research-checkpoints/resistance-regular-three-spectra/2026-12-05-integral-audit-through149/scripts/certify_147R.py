from certify_frames import data,projection_fast,projection, find, verify,constraints,det
from itertools import combinations_with_replacement
from pathlib import Path
from sys import argv
import json
label="147R"
check=argv[1]=="verify"
inp=iter(open(argv[2])) if check else None
def emit(x):
 if check:assert json.loads(next(inp))==x
 else:print(json.dumps(x,separators=(',',':')),flush=True)

def cert(sys):
 if not check:return find(sys)
 l=json.loads(next(inp))
 assert l[0]=="CERT" and verify(sys,l[1])
 return l[1]

for i,l in enumerate(open('GRAM_147R.in')):
 base=data(label,l);G,D,V,W=base
 emit(["BASIS",i])
 if projection(label,base):
  emit(["PROJECTION",i]);continue
 for chosen in ((),[0,1,2]):
  sys=constraints(label,base,chosen)
  if check:
   line=json.loads(next(inp))
   if line==["NEXT"]:continue
   assert line[0]=="CERT" and verify(sys,line[1])
   break
  c=find(sys)
  if c is None:emit(["NEXT"])
  else:emit(["CERT",c]);break
 else:
  H=[j for j,w in enumerate(W) if w]
  L=[j for j,w in enumerate(W) if not w]
  A=[[(-1)**(i+j)*det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(3)] for i in range(3)]
  for a,b in combinations_with_replacement(H,2):
   d=sum(V[a][i]*A[i][j]*V[b][j] for i in range(3) for j in range(3))
   if d%D or d<-2*D:continue
   state=L+[a]+([b] if b!=a else [])
   chosen=list(range(3))+list(range(len(L),len(state)))
   extra={len(L):2} if a==b else {len(L):1,len(L)+1:1}
   emit(["PAIR",a,b])
   s=constraints(label,base,chosen,state,extra);c=cert(s)
   if not check:
    if c is None:emit(["OPEN",a,b])
    else:emit(["CERT",c])
if check:
 assert next(inp,None) is None
 print('Verified 147R exact population and high-pair cases.')
