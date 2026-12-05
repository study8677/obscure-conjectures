"""Exact replay; no floating-point math or numerical optimizer required."""
import json, sys
from itertools import combinations, permutations, zip_longest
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
    Q=[[cf.ip(v,a) for a in A] for v in V]
    return [[cf.ip(v,w) for w in V] for v in Q]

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



def direct(base,c,cert):
    V,W=base[2:];K=len(V);E,U,n=tight(base,tuple(range(r)))
    U += [({j:1},0) for j in range(r,K) if j not in c]
    assert cf.verify((E,U,n),cert)

def active(base,c,B,target,w):
    G,D,V,W=base;K=len(V)
    present=list(range(r))+([target] if target>=r else [])
    E,U,n=tight(base,present,{i:1 for i in present})
    must=[int(i in present) for i in range(K)]
    U += [({j:1},0) for j in range(r,K) if j not in c]
    for i in present:
      for j in range(K):
        if B[i][j]%D or B[i][j]<-(7+W[i]+W[j])*D:
          U.append(({j:1},-must[j]))
      F=[j for j in range(K) if B[i][j] < -3*D and B[i][j]%D==0]
      if W[i]:
        z={j:9-B[i][j]//D for j in F}
        U.append((z,54-sum(z[j]*must[j] for j in z)))
        z={j:9-B[i][j]//D for j in F if W[j]}
        U.append((z,46-sum(z[j]*must[j] for j in z)))
      else:
        z={j:3-B[i][j]//D for j in F}
        U.append((z,18-sum(z[j]*must[j] for j in z)))
    assert cf.verify((E,U,n),w)

def small(base,B,c,pack):
    G,D,V,W=base
    state,w=pack
    assert state==list(range(r))+sorted(c)
    local=[V[u] for u in state];types=[W[u] for u in state];K0=len(state)
    present=list(range(r))
    E,U,n=cf.constraints(key,(G,D,local,types),present,extra={u:1 for u in present})
    must=[int(u in present) for u in range(K0)]
    for a,i in enumerate(present):
        if types[i]:
            z={(a+1)*K0+k:1 for k,t in enumerate(types) if not t}
            U.extend([(z,12),({k:-v for k,v in z.items()},-2)])
        F=[k for k,h in enumerate(state) if B[state[i]][h]<-3*D]
        q=9 if types[i] else 3
        z={k:q-B[state[i]][state[k]]//D for k in F}
        U.append((z,6*q-sum(z[k]*must[k] for k in z)))
        if types[i]:
            z={k:v for k,v in z.items() if types[k]}
            U.append((z,46-sum(z[k]*must[k] for k in z)))
    assert cf.verify((E,U,n),w)

def isolated(base,B,c,pack):
    G,D,V,W=base;K=len(V)
    xs,alt=pack;ban=set()
    for t,cert in xs:
        if t and cert is not None:
            assert t in c and W[t] and t not in ban
            active(base,c,B,t,cert);ban.add(t)
    allowed=[j for j in range(K) if j not in ban and (j<r or j in c)]
    high=[j for j in allowed if W[j]]
    assert high==[0,1,2,3,85] and all(B[i][j]<=-D for i,j in combinations(high,2))
    assert all(B[i][85]==-3*D for i in range(r))
    assert (54-4*2)//10==4 and 28-12-4>6 and 16+1==17
    assert len(alt)==2
    for present,w in zip((False,True),alt):
        chosen=list(range(r))+([85] if present else [])
        E,U,n=cf.constraints(key,base,chosen,extra={85:17} if present else None)
        U += [({j:1},0) for j in range(r,K) if j not in allowed or (j==85 and not present)]
        for s,i in enumerate(chosen):
            t={(s+1)*K+j:1 for j,w in enumerate(W) if not w}
            U.extend([(t,12),({j:-v for j,v in t.items()},-2)])
            U += [({(s+1)*K+j:1},0) for j in high if B[i][j]==-3*D]
        assert cf.verify((E,U,n),w)

def graph(base,B):
    G,D,V,W=base;K=len(V)
    g={j:set() for j in range(r,K)}
    for a,b in combinations(range(r,K),2):
        v=B[a][b]
        if v%D==0 and v>=-(7+W[a]+W[b])*D:
            g[a].add(b);g[b].add(a)
    return g

def full_clique(base,pack):
    cliques=maximal(graph(base,products(base)))
    assert cliques==[tuple(c) for c,_ in pack]
    for c,w in pack:
        assert w is not None
        direct(base,set(c),w)

def orbits(base,pack):
    G,D,V,W=base;B=products(base);K=len(V)
    g={j:set() for j in range(r,K)}
    for a,b in combinations(range(r,K),2):
        v=B[a][b]
        if v%D==0 and v>=-(7+W[a]+W[b])*D:
            g[a].add(b);g[b].add(a)
    cliques=maximal(g)
    lookup={(w,tuple(v)):j for j,(w,v) in enumerate(zip(W,V))}
    sym=[]
    for p in permutations(range(r)):
        if any(W[u]!=W[p[u]] or G[u][v]!=G[p[u]][p[v]] for u in range(r) for v in range(r)):continue
        perm=[lookup.get((w,tuple(v[u] for u in p)),-1) for w,v in zip(W,V)]
        if min(perm)>=0:sym.append(perm)
    ix={c:j for j,c in enumerate(cliques)}
    todo=set(range(len(cliques)));actual=[]
    while todo:
        j=min(todo);c=cliques[j]
        reachable=sorted({ix[tuple(sorted(x[k] for k in c))] for x in sym})
        actual.append(reachable);todo.difference_update(reachable)
    assert [inds for inds,_,_,_ in pack]==actual
    for inds,j,tag,data in pack:
        assert j in inds
        c=set(cliques[j])
        if tag=='D':
            direct(base,c,data)
        elif tag=='A':
            active(base,c,B,0,data)
        elif tag=='S':
            small(base,B,c,data)
        elif tag=='I':
            isolated(base,B,c,data)
        else:
            assert tag=='F'
            xs,w=data; E,U,n=tight(base,tuple(range(r)));ban=set()
            for t,cert in xs:
                if t and cert is not None:
                    assert t in c and W[t] and t not in ban
                    active(base,c,B,t,cert);ban.add(t)
            U += [({j:1},0) for j in range(r,K) if j not in c or j in ban]
            assert cf.verify((E,U,n),w)

with open(sys.argv[1]) as ledger:
    count=0
    for i,(row,cert) in enumerate(zip_longest(sys.stdin,ledger)):
        assert row is not None and cert is not None
        j,tag,w=json.loads(cert);assert i==j
        base=cf.data(key,row)
        if tag=='O':
            orbits(base,w)
        elif tag=='C':
            full_clique(base,w)
        elif tag=='T':
            assert cf.verify(tight(base,tuple(range(r))),w)
        elif tag=='P':
            assert cf.projection_check(key,base,w)
        else:
            assert tag in ('F','N')
            chosen=() if tag=='F' else tuple(range(r))
            assert cf.verify(cf.constraints(key,base,chosen),w)
        count+=1
assert count==13637
print('13637 exact retained-basis certificates verified')
