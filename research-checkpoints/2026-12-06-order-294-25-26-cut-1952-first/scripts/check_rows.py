from collections import Counter
import json,sys
from cut_lattice_edges_filter import C,H,L,zmax,score,make_intervals,edge_test

assert C==1952
T=bytes.maketrans(b'()',b'[]')
counts=Counter()
for raw in sys.stdin.buffer:
 A,B,gap,(req,cap)=json.loads(raw.translate(T))
 assert 2<=len(A)<=4 and len(B)>=2
 assert A==sorted(A) and B==sorted(B)
 assert all(k in (14,16,18,20) and n>0 for k,n in A)
 assert all(k in range(1,26,2) and n>0 for k,n in B)
 assert sum(n for k,n in A)==H and sum(n for k,n in B)==L
 assert sum(k*n for k,n in A)==C and sum(k*n for k,n in B)==C
 ah,al=dict(A),dict(B);q=ah.get(20,0);g=ah.get(14,0);b=ah.get(18,0);h=max(al)
 assert (q,g) in ((0,61),(9,60),(20,60))
 E=sum(n*(k-16)*(k-18) for k,n in A)+sum(n*(k-11)*(k-13) for k,n in B)
 z=zmax-7*E
 assert z>=0 and (-z-H)%7==0 and (z-L)%7==0
 uh=(-z-H)//7;ul=(z-L)//7
 assert (uh-H)%2==(ul-L)%2==0
 f=score(make_intervals(A,B,True),(uh-H)//2)
 w=score(make_intervals(B,A,False),(ul-L)//2)
 assert f+w-882*z==gap<=0
 assert edge_test(A,B,E)==(req,cap) and req<=cap
 counts[q,h]+=1
assert counts=={(0,13):1407,(0,15):14402,(0,17):19335,(0,19):4969,(0,21):64,(9,13):1036,(9,15):9144,(9,17):8277,(9,19):985,(20,13):46,(20,15):53}
print(sum(counts.values()),sorted(counts.items()))
