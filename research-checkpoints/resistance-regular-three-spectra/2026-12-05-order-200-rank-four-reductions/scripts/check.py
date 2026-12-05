"""Exact replay; no floating-point math or numerical optimizer required."""
import json, sys
from itertools import combinations, zip_longest
import certify_frames as cf
key="200_27_28_4"
cf.CASES[key]=(4,200,27,28,6,20,30,76,124,336,1,1)
r=4

def tight(base,chosen,extra=None):
    V,W=base[2:];K=len(V)
    E,U,n=cf.constraints(key,base,chosen,extra=extra)
    for s,i in enumerate(chosen):
        if W[i]:
            z={(s+1)*K+j:1 for j,w in enumerate(W) if not w}
            U.extend([(z,12),({j:-v for j,v in z.items()},-2)])
    return E,U,n

def products(base):
    G,D,V,W=base
    A=[[(-1)**(i+j)*cf.det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
    return [[cf.ip([cf.ip(v,a) for a in A],w) for w in V] for v in V]

def maximal(g):
    out=[]
    def visit(r,p,x):
        if not p and not x:
            out.append(tuple(sorted(r)));return
        u=max(p|x,key=lambda i:len(g[i]&p))
        for i in sorted(p-g[u]):
            visit(r|{i},p&g[i],x&g[i])
            p.remove(i);x.add(i)
    visit(set(),set(g),set())
    return sorted(out)


with open(sys.argv[1]) as ledger:
    target={}
    for line in ledger:
        i,tag,proof=json.loads(line)
        assert i not in target
        target[i]=(tag,proof)
seen=set()
for i,row in enumerate(sys.stdin):
    if i not in target:continue
    seen.add(i)
    tag,cert=target[i]
    base=cf.data(key,row)
    if tag=='T':
        assert cf.verify(tight(base,tuple(range(r))),cert)
        continue
    assert tag=='C'
    G,D,V,W=base;B=products(base);K=len(V)
    g={j:set() for j in range(r,K)}
    for a,b in combinations(range(r,K),2):
        v=B[a][b]
        if v%D==0 and v>=-(7+W[a]+W[b])*D:
            g[a].add(b);g[b].add(a)
    assert maximal(g)==[tuple(c) for c,_ in cert]
    for c,w in cert:
        assert w is not None
        c=set(c)
        E,U,n=tight(base,tuple(range(r)))
        U += [({j:1},0) for j in range(r,K) if j not in c]
        assert cf.verify((E,U,n),w)
assert seen==set(target)
assert len(seen)>=21
print(len(seen),'additional exact rank-four basis exclusions verified')
