from tie_break_147W import *
from pathlib import Path
case='147W'
rows=open('FAST_147W.in').read().splitlines()
for idx in (20,26,275):
 base=data(case,rows[idx]);G,D,V,W=base
 tok,pair=prepare(base)
 g=Path(f'GLOBAL_147W_{idx}.jsonl')
 A=[[(-1)**(i+j)*det([u[:j]+u[j+1:] for k,u in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
 av=[tuple(ip(v,w) for w in A) for v in V]
 def compat(i,j):
  p=ip(av[i],V[j]);return p%D==0 and p>=D*(-2 if W[i] or W[j] else -3)
 initial=set(range(r))|{j for j in range(r,len(V)) if all(compat(j,i) for i in range(r))}
 live=set(initial);gone=set();closed=False
 for row in map(json.loads,g.read_text().splitlines()):
  k=row[0]
  if k=="BASIS":
   assert row[1]==idx and set(row[2])==initial
  elif k=="REMOVE":
   j,P,c=row[1:];assert live<=set(P)<=initial and P[:r]==list(range(r)) and len(P)==len(set(P)) and P[:r]==list(range(r)) and j>=r and P[j] in live and len(P)==len(set(P))
   assert verify(constraints(case,base,[*range(r),j],P,{j:1}),c)
   live.remove(P[j]);gone.add(P[j])
  elif k=="CLOSED":
   P,c=row[1:];assert live<=set(P)<=initial and P[:r]==list(range(r)) and len(P)==len(set(P))
   assert verify(constraints(case,base,list(range(r)),P),c);closed=True
  elif k=="ACTIVE":
   assert set(row[1])==live
  else:raise AssertionError(row)
 f=Path(f'COND_147W_{idx}.jsonl')
 if f.is_file():
  init=set(range(r))|{i for i in initial if i>=r and tok(i) and all(pair(i,j) for j in range(r))}
  live2=set();active=False
  for row in map(json.loads,f.read_text().splitlines()):
   k=row[0]
   if k=="INIT":
    _,n,P,g1=row;assert n==idx and set(g1)<=gone and set(P)==init-set(g1)
    live2=set(P);active=True
   elif k=="REMOVE":
    assert active
    i,P,c=row[1:]
    assert i>=r and i in live2 and P[:r+1]==[*range(r),i] and len(P)==len(set(P))
    assert (live2-set(range(r))-{i}) & {j for j in live2 if pair(i,j)} <=set(P)
    assert verify(constraints(case,base,[*range(r),r],P,{r:1}),c)
    live2.remove(i)
   elif k=="CLOSED":
    assert active
    P,c=row[1:]
    assert live2<=set(P) and P[:r]==list(range(r)) and len(P)==len(set(P))
    assert verify(constraints(case,base,list(range(r)),P),c)
    closed=True
   elif k=="OPEN":
    assert set(row[1])==live2
   else:raise AssertionError(row)
 assert closed
 print(idx,'closed',len(gone),flush=True)
