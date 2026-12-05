"""Replay maximal-clique coverage and conditional exact exclusions independently."""
from certify_frames import *
from itertools import combinations
from sys import argv
case,code,first,tail=argv[1:]
r=CASES[case][0]
manifest160=json.load(open("CASES_160.json")) if case.startswith("160_") else {}
wanted={j for row in map(json.loads,open(first)) if isinstance(row,list)
        for j,k,v in [row] if k=="OPEN"}
f=iter(map(json.loads,open(tail)))
chunk=next(f)
count=Counter()
for i,row in enumerate(open(code)):
 if i not in wanted:continue
 assert chunk==["BASIS",i]
 base=data(case,row)
 G,D,V,W=base
 A=[[(-1)**(i+j)*det([z[:j]+z[j+1:] for k,z in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
 U=[tuple(ip(w,z) for z in A) for w in V]
 def valid(i,j):
  t=ip(U[i],V[j])
  if case.startswith("147"):lb=-2 if W[i] or W[j] else -3
  else:
   _,n,d,e,x,y,z,*_=CASES[case]
   F=CASES[case][-2]
   lb=F*min(0,y+z-((e if W[i] else d)+(e if W[j] else d)))-F*y*z//n
  _,n,d,e,x,y,z,l,h,S,F,mh=CASES[case]
  off=F*y*z//n
  if case.startswith("160_"):lb=manifest160[case][11][W[i]][W[j]]
  if t%(D*F)!=((-off)%F)*D or t<lb*D:return False
  policy=manifest160[case][12] if case.startswith("160_") else None
  same_ok=policy==-1 or (policy in (0,3) and not W[i] and not W[j]) or (policy==1 and W[i] and W[j])
  if not case.startswith(("180_","184_","185_","187_","189_","190_","192_")) and (case in ("147V","154B") or (policy is None and W[i] and W[j])):
   return all(abs(U[i][a]*U[j][b]-U[j][a]*U[i][b])<=D**2 for a,b in combinations(range(r),2))
  return True
 P={j for j in range(r,len(V)) if all(valid(j,i) for i in range(r))}
 N={j:{k for k in P if j!=k and valid(j,k)} for j in P}
 expected=set()
 def recurse(R,P,X):
  if not P and not X:
   if {W[j] for j in (*range(r),*R)}=={0,1}:expected.add(frozenset(R))
   return
  if not P:return
  v=max(P|X,key=lambda j:len(P&N[j]))
  for j in list(P-N[v]):
   recurse((*R,j),P&N[j],X&N[j])
   P.remove(j);X.add(j)
 recurse((),P,set())
 chunk=next(f)
 while isinstance(chunk,list) and chunk[0]=="CLIQUE":
  C=frozenset(chunk[1]);assert C in expected
  expected.remove(C)
  live=set(range(r))|set(C)
  while True:
   row=next(f);k=row[0]
   if k=="OPEN" and case=="192_20_22_2":
    from tail192_20_22 import check
    J=row[1];assert J[:r]==list(range(r)) and len(J)==len(set(J)) and set(J)==live
    assert check(base,J)>0
    count["OPEN"]+=1
    break
   if k=="OPEN" and case=="184_27_30_3":
    from sympy import Matrix
    J=row[1];assert J[:r]==list(range(r)) and set(J)==live and len(J)==8
    E,_,K=constraints(case,base,(),J)
    R,piv=Matrix([[a.get(j,0) for j in range(K)]+[b] for a,b in E]).rref()
    assert piv==tuple(range(K))
    m=[R[i,K]+int(i<r) for i in range(K)]
    high=[J[i] for i in range(K) if W[J[i]]]
    low=[J[i] for i in range(K) if not W[J[i]]]
    assert len(high)==len(low)==4
    assert all(m[J.index(i)]==13 for i in low)
    assert sorted(m[J.index(i)] for i in high)==[33]*4
    assert {tuple(V[i]) for i in high}=={tuple(2*a for a in V[j]) for j in low}
    assert all(ip(U[i],V[j])==D*(3 if i==j else -1) for i in low for j in low)
    # See ORDER_184_TETRAHEDRAL_TAIL.md for the short graph contradiction.
    assert all(6*h>13*13 for h in (33,))
    count["OPEN"]+=1
    break
   if k=="OPEN" and case in ("153A","154A"):
    from sympy import Matrix
    J=row[1];assert live<=set(J) and J[:r]==list(range(r))
    E,_,K=constraints(case,base,(),J)
    R,piv=Matrix([[a.get(j,0) for j in range(K)]+[b] for a,b in E]).rref()
    if case=="153A":
     assert any(R[i,K].q!=1 and all(R[i,j].q==1 for j in range(K)) for i in range(R.rows))
    else:
     assert piv==tuple(range(K))
     w=[R[i,K]+(9 if i<r else 0) for i in range(K)]
     H=[J[i] for i in range(K) if W[J[i]]]
     assert [w[i] for i in range(K) if W[J[i]]]==[30]*4
     assert [w[i] for i in range(K) if not W[J[i]]]==[34]
     assert all(ip(U[i],V[j])==D*(6 if i==j else -2) for i in H for j in H)
    count["OPEN"]+=1
    break
   if k=="OPEN" and case=="150A":
    J=row[1];assert live<=set(J) and J[:r]==list(range(r))
    hi=[V[j] for j in J if W[j]]
    low=[V[j] for j in J if not W[j]]
    assert len(hi)==3 and all(sum(h[a] for h in hi)==0 for a in range(r))
    assert all(ip(U[j],V[k])==D*(8 if j==k else -4) for j in J if W[j] for k in J if W[k])
    assert all([2*v for v in l] in hi or [-2*v for v in l] in hi for l in low)
    count["OPEN"]+=1
    break
   if k=="OPEN" and case=="148A":
    from sympy import Matrix
    J=row[1];assert live<=set(J) and J[:r]==list(range(r))
    E,_,K=constraints(case,base,(),J)
    R,piv=Matrix([[u.get(j,0) for j in range(K)]+[b] for u,b in E]).rref()
    assert piv==tuple(range(K)) and any(R[i,K].q!=1 or R[i,K]<0 for i in range(K))
    count["OPEN"]+=1
    break
   assert k in ("REMOVE","CLOSED")
   J=row[1]
   assert J[:r]==list(range(r)) and len(J)==len(set(J)) and live<=set(J)<=set(range(r))|set(C)
   if k=="REMOVE":
    j,c=row[2:];assert j>=r and J[j] in live
    live.remove(J[j])
    assert verify(constraints(case,base,[*range(r),j],J,{j:CASES[case][-1] if W[J[j]] else 1}),c)
   else:
    assert verify(constraints(case,base,list(range(r)),J),row[2])
    break
   count[k]+=1
  if k=="CLOSED":count["CLOSED"]+=1
  chunk=next(f)
 assert not expected
assert chunk==count and next(f,None) is None
print('Replayed',dict(count),'with maximal-clique coverage.')
