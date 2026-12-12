#!/usr/bin/env python3
"""Exact finite comparison of the 16-vertex counterexample and every tree shape of diameter 5."""
from collections import Counter, deque
from itertools import product
import json
from pathlib import Path

def graph(vertices, edges):
    adj=[[] for _ in range(vertices)]
    for u,v in edges:
        assert 0<=u<vertices and 0<=v<vertices and u!=v and v not in adj[u]
        adj[u].append(v);adj[v].append(u)
    return adj

def bfs_all(adj):
    mat=[]
    for root in range(len(adj)):
        row=[None]*len(adj)
        row[root]=0
        todo=deque([root])
        while todo:
            x=todo.popleft()
            for y in adj[x]:
                if row[y] is None:
                    row[y]=row[x]+1
                    todo.append(y)
        assert None not in row
        mat.append(row)
    return mat

def floyd(vertices,edges):
    mat=[[0 if a==b else vertices+1 for b in range(vertices)] for a in range(vertices)]
    for u,v in edges:mat[u][v]=mat[v][u]=1
    for k in range(vertices):
        for i in range(vertices):
            for j in range(vertices):
                mat[i][j]=min(mat[i][j],mat[i][k]+mat[k][j])
    assert max(map(max,mat))<vertices
    return mat

def witness():
    k=5
    start=lambda i:1+k*i
    return ([(0,start(i)) for i in range(3)]+
            [(start(i)+j,start(i)+j+1) for i in range(3) for j in range(k-1)]+
            [(start(i)+k-1,start(j)+k-1) for i in range(3) for j in range(i+1,3)])

def wiener(mat):return sum(mat[i][j] for i in range(len(mat)) for j in range(i))

def positive_partitions(n,lower=1):
    if n==0:
        yield ()
    else:
        for a in range(lower,n+1):
            for r in positive_partitions(n-a,a):
                yield (a,)+r

def make_tree(left,right):
    E=[(0,1)]
    nxt=2
    for side,P in enumerate((left,right)):
        for a in P:
            child=nxt
            E.append((side,child));nxt+=1
            for j in range(a-1):
                E.append((child,nxt));nxt+=1
    return E

def max_tree(n):
    best=0;who=None;count=0
    for a in range(3,n-2):
        P=[p for p in positive_partitions(a-1) if p[-1]>=2]
        Q=[q for q in positive_partitions(n-a-1) if q[-1]>=2]
        for left,right in product(P,Q):
            E=make_tree(left,right)
            assert len(E)==n-1
            D=bfs_all(graph(n,E))
            value=wiener(D)
            assert max(map(max,D))==5
            formula=a*(n-a)+(n-1)*(n-2-len(left)-len(right))+n*(n-2)-sum(x*x for x in left+right)
            assert value==formula
            count+=1
            if value>best:best=value;who=(left,right)
    return best,who,count

if __name__=='__main__':
    E=witness()
    d=floyd(16,E)
    assert d==bfs_all(graph(16,E))
    print('edges',E)
    print('diameter',max(map(max,d)),'Wiener',wiener(d),
          'distance histogram',sorted(Counter(d[i][j] for i in range(16) for j in range(i)).items()))
    for i in range(16):
        for j in range(16):
            if i==j: val=0
            elif i==0 or j==0:val=(max(i,j)-1)%5+1
            else:
                a,t=divmod(i-1,5);b,s=divmod(j-1,5)
                val=abs(t-s) if a==b else min(t+s+2,9-t-s)
            assert val==d[i][j]
    print('witness distance formula checked on all 256 ordered pairs')
    t,who,c=max_tree(16)
    print('tree maximum',t,'branch sizes',who,'complete ordered side partitions',c)
    assert len(E)==18 and wiener(d)==390 and max(map(max,d))==5 and t==388
    cert=json.loads((Path(__file__).resolve().parent.parent/'certificates'/'witness.json').read_text())
    expected=dict(graph_edges=[list(e) for e in E], diameter=max(map(max,d)),
                  graph_wiener=wiener(d), tree_maximum=t,
                  tree_attainment_edges=[list(e) for e in make_tree(*who)],
                  ordered_tree_shapes=c)
    assert cert==expected
    print('Independent graph and tree replays match the witness certificate.')
