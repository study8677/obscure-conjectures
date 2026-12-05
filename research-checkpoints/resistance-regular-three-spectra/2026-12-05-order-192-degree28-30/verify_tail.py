#!/usr/bin/env python3
"""Verify all OPEN entries with exact structural-neighborhood certificates."""
from certify_frames import data,constraints,det,ip,verify
from sys import argv
import json
Q='192_28_30_4'
def system(line):
    B=data(Q,line); G,D,V,W=B
    r=4; K=len(V)
    E,U,dim=constraints(Q,B,list(range(r)))
    A=[[(-1)**(a+b)*det([row[:b]+row[b+1:] for z,row in enumerate(G) if z!=a])
        for b in range(r)] for a in range(r)]
    for i in range(r):
        if not W[i]:continue
        low_neigh={(1+i)*K+j:1 for j in range(K) if not W[j]}
        lb=max([5]+[2-G[i][j] for j in range(r) if i!=j and W[j] and G[i][j]<-4])
        U.extend(((low_neigh,10),({j:-a for j,a in low_neigh.items()},-lb)))
        v=[ip(row,V[i]) for row in A]
        tiny=[j for j in range(K) if W[j] and ip(v,V[j]) < -4*D]
        cap=min([4]+[G[i][j]+9 for j in tiny if j<r])
        U.append(({(1+i)*K+j:1 for j in tiny},cap))
    return E,U,dim
def run(bases,ledger,cert):
    todo=[v[0] for v in map(json.loads,open(ledger)) if isinstance(v,list) and v[1]=='OPEN']
    witnesses={}
    for j,node in map(json.loads,open(cert)):
        assert type(j) is int and j not in witnesses
        witnesses[j]=node
    assert set(witnesses)==set(todo)
    done=[]
    for j,line in enumerate(open(bases)):
        if j in witnesses:
            assert verify(system(line),witnesses[j])
            done.append(j)
    assert done==todo
    print('Verified additional structural-neighborhood certificates:',done)
if __name__=='__main__':
    run(*argv[1:])
