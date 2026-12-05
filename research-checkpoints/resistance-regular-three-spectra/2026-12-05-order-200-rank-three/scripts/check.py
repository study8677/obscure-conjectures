"""Exact replay; no floating-point math or numerical optimizer required."""
import json, sys
from itertools import combinations, zip_longest
import certify_frames as cf
key="200_27_28_3"
cf.CASES[key]=(3,200,27,28,6,20,30,132,68,336,1,1)
r=3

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

def support_case(i,base,pack):
    G,D,V,W=base;B=products(base);K=len(V)
    g={j:set() for j in range(r,K)}
    for a,b in combinations(range(r,K),2):
        v=B[a][b]
        if v%D==0 and v>=-(7+W[a]+W[b])*D:
            g[a].add(b);g[b].add(a)
    cliques=pack[f'cliques-{i}']
    assert maximal(g)==[tuple(c) for c,_ in cliques]
    live=[]
    for c,w in cliques:
        c=set(c)
        if w is None:
            live.append(c)
        else:
            E,U,n=tight(base,tuple(range(r)))
            U += [({j:1},0) for j in range(r,K) if j not in c]
            assert cf.verify((E,U,n),w)
    c,=live
    allowed={44} if i==54 else set()
    assert allowed<=c and all(W[j] for j in allowed)
    active=pack[f'active-{i}']
    assert [j for j,_ in active]==sorted(j for j in c if W[j] and j not in allowed)
    for j,w in active:
        present=list(range(r))+[j]
        E,U,n=tight(base,present,{i:1 for i in present})
        must=[int(i in present) for i in range(K)]
        U += [({j:1},0) for j in range(r,K) if j not in c]
        for u in present:
            for v in range(K):
                if B[u][v]%D or B[u][v]<-(7+W[u]+W[v])*D:
                    U.append(({v:1},-must[v]))
            F=[v for v in range(K) if B[u][v]<-3*D and B[u][v]%D==0]
            if W[u]:
                z={v:9-B[u][v]//D for v in F}
                U.append((z,54-sum(z[v]*must[v] for v in z)))
                z={v:9-B[u][v]//D for v in F if W[v]}
                U.append((z,46-sum(z[v]*must[v] for v in z)))
            else:
                z={v:3-B[u][v]//D for v in F}
                U.append((z,18-sum(z[v]*must[v] for v in z)))
        assert cf.verify((E,U,n),w)
    E,U,n=tight(base,tuple(range(r)))
    U += [({j:1},0) for j in range(r,K) if j not in c or W[j]]
    assert cf.verify((E,U,n),pack['no-fourth-54' if i==54 else 'no-extra-74'])
    if i==54:
        high=[0,1,2,44]
        assert all(W[j] for j in high)
        assert all(B[a][b]==-3*D for a,b in combinations(high,2))
        assert (54-4*2)//12==3 and 28-12-3>6
        assert 68==4*17 and 28-(17-1)==12
        assert 18-(17-2)==3
        e=12*17
        sq=e+2*3*(17*16//2)
        assert 4*((e*e+sq-1)//sq)>132

with open(sys.argv[1]) as ledger:
    count=0
    for i,(row,cert) in enumerate(zip_longest(sys.stdin,ledger)):
        assert row is not None and cert is not None
        j,tag,w=json.loads(cert);assert i==j
        base=cf.data(key,row)
        if tag=='S':
            assert i in (54,74)
            support_case(i,base,w)
        elif tag=='T':
            assert cf.verify(tight(base,tuple(range(r))),w)
        elif tag=='P':
            assert cf.projection_check(key,base,w)
        else:
            assert tag in ('F','N')
            chosen=() if tag=='F' else tuple(range(r))
            assert cf.verify(cf.constraints(key,base,chosen),w)
        count+=1
assert count==205
print('205 exact retained-basis certificates verified, including both support cases')
