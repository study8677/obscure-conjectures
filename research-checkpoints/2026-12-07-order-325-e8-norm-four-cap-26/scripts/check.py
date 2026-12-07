from itertools import combinations, product

def support(vals,J):
    z=[0]*8
    for j,x in zip(J,vals,strict=True):
        z[j]=x
    return tuple(z)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

roots={support(vals,J) for J in combinations(range(8),2) for vals in product((-2,2),repeat=2)}
roots|={z for z in product((-1,1),repeat=8) if sum(z)%4==0}
assert len(roots)==240 and all(dot(z,z)==8 for z in roots)
V={support((x,),[i]) for i in range(8) for x in (-4,4)}
V|={support(vals,J) for J in combinations(range(8),4) for vals in product((-2,2),repeat=4)}
V|={tuple(3*x if j==i else x for j,x in enumerate(s))
    for i in range(8) for s in product((-1,1),repeat=8)
    if (sum(s)+2*s[i])%4==0}
assert len(V)==2160 and all(sum(z)%4==0 and dot(z,z)==16 for z in V)
start=(4,0,0,0,0,0,0,0)
# All 240 roots are reflections; breadth-first traversal certifies
# that the full norm-four vector inventory is one orbit.
todo=[start]
seen={start}
for p in todo:
    for r in roots:
        pr=dot(p,r)
        assert pr%4==0
        q=tuple(x-pr//4*y for x,y in zip(p,r,strict=True))
        if q not in seen:
            assert q in V
            todo.append(q)
            seen.add(q)
assert seen==V

S=sorted(z for z in roots if dot(start,z)==4)
D=list(range(7))
assert len(S)==64
masks=[sum(1<<i for i,x in enumerate(z[1:]) if x==-1) for z in S]
assert set(masks)=={m for m in range(128) if m.bit_count()%2==0}
for i,x in enumerate(S):
    for j,y in enumerate(S):
        assert (dot(x,y)<0)==((masks[i]^masks[j]).bit_count()==6)

E=[127^(1<<i) for i in D]
W=[w for w in range(128) if w.bit_count()<=3]
assert len(W)==64
assert all(sum((-1)**((v&m).bit_count()+(w&m).bit_count()) for m in masks)
           ==(64 if v==w else 0) for v in W for w in W)
values=[sum((-1)**((w&e).bit_count()) for e in E) for w in W]
assert values[0]==7 and min(values)==-5
assert (64*5)//(7+5)==26
print('roots, norm-four vectors, unit section',len(roots),len(V),len(S))
print('spectral values',sorted(set(values)),'independent set upper bound',26)
