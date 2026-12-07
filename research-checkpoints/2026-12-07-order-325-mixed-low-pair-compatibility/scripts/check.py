from pathlib import Path
from itertools import combinations_with_replacement
import json,sys
from model import P,patterns
from pairs import compatible

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

root=Path(__file__).resolve().parents[1]
names=[
 '2026-12-07-order-325-star-cocktail-farkas-certificates',
 '2026-12-07-order-325-no-c4-c6-paired-halves',
 '2026-12-07-order-325-c6-owner-pair-cap',
 '2026-12-07-order-325-mixed-common-moment-caps',
 '2026-12-07-order-325-c5-half-pair-matching',
]
paths=list(map(Path,sys.argv[1:])) or [root.parent/n/'certificate.json' for n in names]
assert len(paths)==5
old=[json.loads(p.read_text()) for p in paths]
assert [len(p) for p in old[:4]]==[219,14,2,19]
earlier=set().union(*(set(p)for p in old[:4]))
matching=old[4]
remain={','.join(map(str,c)):c for c in P
        if any(c[:4]) and not c[-1] and ','.join(map(str,c)) not in earlier}
assert len(remain)==8
branches={(key,k) for key,c in remain.items() for k in range(c[5]//2+1)
          if str(k) not in matching.get(key,{})}
assert len(branches)==7
cert=json.loads((root/'certificate.json').read_text())
applied={(key,int(k))for key,trees in cert.items()for k in trees}
assert len(applied)==6 and applied<=branches
left=branches-applied
assert left=={('0,0,0,4,0,2,1,0',0)}
totals=[0,0]
for key,k in sorted(applied):
    c=remain[key]
    Y,r,l,Q,sigs,groups,R=patterns(c,pair_edges=k,details=True)
    d=len(r)
    N=len(Y)
    bad={(i,j) for i,j in combinations_with_replacement(range(N),2)
         if not compatible(groups,R,d,Y[i],sigs[i],Y[j],sigs[j])}
    base=[(1,*y[1:],-y[0]) for y in Y]
    rhs=(*r,*l,-Q)
    def apply(node,off):
        if node[0]=='conflict':
            _,i,j,left,right=node
            assert i<j and (i,j) in bad and i not in off and j not in off
            a,b=apply(left,off|{i})
            u,v=apply(right,off|{j})
            return a+u+1,b+v
        assert len(node)==2 and node[0]=='leaf'
        kept=[i for i in range(N) if i not in off]
        caps=[i for i in kept if (i,i) in bad]
        b=rhs+(-1,)*len(caps)
        w=[0]*len(b)
        inds=set()
        for i,x in node[1]:
            assert i not in inds and 0<=i<len(w) and type(x) is int
            inds.add(i)
            w[i]=x
        assert all(x>=0 for x in w[d:])
        for i in kept:
            a=base[i]+tuple(-int(i==j) for j in caps)
            assert dot(w,a)<=0
        assert dot(w,b)>0
        return 0,1
    splits,leaves=apply(cert[key][str(k)],set())
    print(key,'matching size',k,'types',N,'conflicts',len(bad),'splits',splits,'leaves',leaves)
    totals[0]+=splits;totals[1]+=leaves
assert totals==[15,21]
print('remaining mixed packing and matching size',sorted(left))
