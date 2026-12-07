from fixture import *
from gauss import invert
from math import lcm
from collections import Counter
from pathlib import Path
import json

ix={tuple(x):i for i,x in enumerate(G)}
moves=set()
for i in range(27):
    for j in range(i):
        if G[i][j]!=1:continue
        coeff=tuple(x-y for x,y in zip(G[i],G[j]))
        mv=tuple(ix[tuple(x-(G[k][i]-G[k][j])*d for x,d in zip(G[k],coeff))] for k in range(27))
        assert len(set(mv))==27
        moves.add(mv)
assert len(moves)==36
A=[sum(1<<j for j,x in enumerate(row) if x==1)for row in G]
records=json.loads((Path(__file__).resolve().parents[1]/'certificate.json').read_text())
assert [(int(k),sum(w['rank7'] for w in row['orbits'])) for k,row in sorted(records.items(),key=lambda x:int(x[0]))]==[(7,0),(8,0),(9,1),(10,0),(11,2)]
for m in range(7,12):
 cert={tuple(w['omission']):w for w in records[str(m)]['orbits']}
 full=(1<<27)-1
 ok=set()
 for J in combinations(range(27),27-m):
     om=0;t=0
     for i in J:om|=1<<i;t^=A[i]
     if t&~om:continue
     if all((A[i]&~om).bit_count()>=6 for i in range(27) if not om>>i&1):
         ok.add(J)
 assert len(ok)==records[str(m)]["eligible"]
 print(m,'eligible',len(ok),flush=True)
 while ok:
     om=min(ok);queue=[om];known={om}
     for J in queue:
         for mv in moves:
             S=tuple(sorted(mv[i] for i in J))
             if S not in known:known.add(S);queue.append(S)
     assert known<=ok
     ok-=known
     record=cert.pop(om)
     assert len(known)==record["orbit"]
     sel=[i for i in range(27) if i not in om]
     B=[]
     for i in sel:
         C=B+[i]
         inv=invert([[G[j][k]for k in C]for j in C])
         if inv is not None:
             B=C
             if len(C)==7:break
     if len(B)<7:
         assert not record['rank7']
         print(om,len(known),'deficient',flush=True);continue
     E=[[sum(G[i][B[j]]*inv[j][k]for j in range(7))for k in range(7)]for i in range(27)]
     Y={}
     for bits in range(128):
         S=[i for i in range(7) if bits>>i&1]
         q=sum(inv[i][j] for i in S for j in S)
         if q>3:continue
         z=tuple(sum(row[j] for j in S) for row in E)
         if any(z[i] not in (0,1) for i in sel):continue
         s=sum(z)/18
         k=sum(z[i]for i in sel)
         Y[z]=(q,s,k)
     assert record['rank7'] and len(Y)==record['patterns']
     print(om,len(known),len(Y),flush=True)
     for M,H,K in [(35,154,14),(39,84,18)]:
         CC=F(325,M)-F(3,2)
         L=325-H
         B={};Ns={}
         for z,(q,s,k) in Y.items():
             if (1-s)**2>CC*(3-q) or k%2 and q>=F(9,4):continue
             dx=q-1+(1-s)**2/CC
             cap=min(L,int(2//dx)) if dx>0 else L
             if k>K+3:cap=min(cap,1)
             B[z]=q;Ns[z]=cap
         rhs=[M-sum(G[i][j]for i in sel) for j in range(27)]+[L]
         mat=[[*z,1] for z in B]
         rowrecord=record["rows"][int(M==39)]
         assert rowrecord["M"]==M
         dual=[F(0)]*28
         for j,w in rowrecord["weights"]:dual[j]=F(w)
         V=sum(x*y for x,y in zip(rhs,dual))+sum(Ns[z]*min(0,B[z]-sum(x*y for x,y in zip(row,dual))) for z,row in zip(B,mat))
         t=(2*m+V-63-F((M-9)*3*M,2*325))/(M-14)
         assert V==F(rowrecord["low"])
         assert t==F(rowrecord["trace"])
         print(M,V,t,flush=True)
 assert not cert
