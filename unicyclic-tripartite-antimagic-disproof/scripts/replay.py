#!/usr/bin/env python3
"""Build the graph and check its labeling, using no Lean data or libraries."""
from collections import Counter
from pathlib import Path
import json
from sys import argv

def verify(t):
    p=3*(t+1)
    edges=[(0,1),(0,2),(1,2)]+[(i,3+i*t+j) for i in range(3) for j in range(t)]
    assert len(edges)==p and len(set(edges))==p
    adj=[set() for _ in range(p)]
    for a,b in edges:
        assert 0<=a<b<p
        adj[a].add(b); adj[b].add(a)
    assert all(len(adj[v])==1 for v in range(3,p))
    assert all(len(adj[v])==t+2 for v in range(3))
    assert all({a for a in adj[b] if a<3}==({0,1,2}-{b}) for b in range(3))
    colors=[i for i in range(3)]+[(i+1)%3 for i in range(3) for _ in range(t)]
    assert all(colors[u]!=colors[v] for u,v in edges)
    pending=[0]; visited={0}
    while pending:
        a=pending.pop()
        for b in adj[a]-visited:
            visited.add(b); pending.append(b)
    assert len(visited)==p
    center_min=sum(range(1,t+4)); leaf_max=4*p-1
    assert t>=18 and center_min>leaf_max
    edge_label=[4,5,6]+list(range(3*t+7,6*t+7))
    leaf_target=6*t+13
    labels=[1,2,3]+[leaf_target-x for x in edge_label[3:]]
    assert sorted(labels+edge_label)==list(range(1,2*p+1))
    weights=labels[:]
    for (a,b),v in zip(edges,edge_label):
        weights[a]+=v; weights[b]+=v
    assert all(weights[a]!=weights[b] for a,b in edges)
    assert len(set(weights))==4
    print(f't={t} vertices={p} edges={len(edges)} lower_gap={center_min-leaf_max} weights={dict(sorted(Counter(weights).items()))}')
    return dict(vertices=p,edges=[list(e) for e in edges],vertex_labels=labels,
                edge_labels=edge_label,weights=weights,hub_min=center_min,leaf_max=leaf_max)

if __name__ == '__main__':
    if len(argv)>2: raise SystemExit("usage: replay.py [leaves-per-hub]")
    if len(argv)==2:
        verify(int(argv[1]))
    else:
        cert=Path(__file__).resolve().parent.parent/'certificates'/'witness.json'
        assert verify(18)==json.loads(cert.read_text())
        print('Independent replay matches the fixed certificate.')
