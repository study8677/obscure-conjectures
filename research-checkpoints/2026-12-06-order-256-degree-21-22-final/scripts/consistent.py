import sys
allowed=set()
for row in sys.stdin:
 k,A,B,p,q,c,ct=map(int,row.split())
 assert p==q==0 and ct in (0,1)
 if ct:allowed.add((k,A,B,c))
 print(row.rstrip())
pairs={(A,B) for _,A,B,_ in allowed}
assert pairs=={(1,15),(2,14),(5,11),(1,13),(3,11),(4,10),(5,9),(6,8),(7,7)}
neighbors={i:{b if a==i else a for a,b in pairs if i in (a,b)} for i in range(1,16)}
consistent={(k,a,b,c) for k,a,b,c in allowed if c==0 or neighbors[a]&neighbors[b]}
assert {(a,b) for _,a,b,_ in consistent}=={(1,15),(1,13),(2,14),(7,7)}
assert all(c==0 for _,a,b,c in consistent if (a,b)==(2,14))
print("possible after shared-host consistency",sorted(consistent))
