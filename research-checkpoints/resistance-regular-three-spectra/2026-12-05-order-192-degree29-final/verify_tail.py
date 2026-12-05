#!/usr/bin/env python3
"""Exact verification of the final basis and every other entry in its shard."""
from itertools import combinations
from collections import Counter
from sys import argv
import json
from certify_frames import CASES,data,det,ip,constraints,verify,projection_check
from compact_frames import minimum_over_caps

label='192_29_30_4'
target=296689
start=290000

def structural_system(line):
    r,n,d,e,x,y,z,l,h,S,F,mh=CASES[label]
    assert F==1 and r==4 and mh==1
    G,D,V,W=base=data(label,line)
    A=[[(-1)**(i+j)*det([q[:j]+q[j+1:] for k,q in enumerate(G) if k!=i])
        for j in range(r)] for i in range(r)]
    Y=[tuple(ip(v,row) for row in A) for v in V]
    off=y*z//n
    def valid(i,j):
        p=ip(Y[i],V[j])
        lb=min(0,y+z-((e if W[i] else d)+(e if W[j] else d)))-off
        if p % D or p<D*lb:return False
        return all(abs(Y[i][a]*Y[j][b]-Y[i][b]*Y[j][a])<=D**2
                   for a,b in combinations(range(r),2))
    cap=[]
    for i,v in enumerate(V):
        q=ip(Y[i],v)//D
        assert ip(Y[i],v)==D*q and q>0
        cap.append((S*q-sum(V[i][j]**2 for j in range(r)))//q**2)
    J=[*range(r),*(i for i in range(r,len(V)) if cap[i]>0 and all(valid(i,j) for j in range(r)))]
    E,U,m=constraints(label,base,list(range(r)),J)
    U=list(U)
    for i,j in enumerate(J):U.append(({i:1},cap[j]))
    for i in range(r,len(J)):
        a=J[i]
        for j in range(i+1,len(J)):
            b=J[j]
            if not valid(a,b):U.append(({i:cap[b],j:cap[a]},cap[a]*cap[b]))
    return E,U,m

def run(bases,ledger,tail):
    with open(tail) as f:
        pos,ok,t=json.loads(next(f))
        assert pos==target and ok is True and t[0]=='CLOSED' and len(t)==2
        assert next(f,None) is None
    count=Counter()
    with open(ledger) as f:
        for i,line in enumerate(open(bases)):
            j,k,v=json.loads(next(f));assert j==i
            b=data(label,line)
            if i+start==target:
                assert k=='OPEN' and v is None and verify(structural_system(line),t[1])
            elif k=='M':
                E,U,n=constraints(label,b,list(range(4)))
                assert minimum_over_caps(E,U,n,len(b[2]),4,v)
            elif k=='F':
                assert verify(constraints(label,b),v)
            elif k=='P':
                assert projection_check(label,b,v)
            else:
                raise AssertionError(k)
            count[k]+=1
        assert json.loads(next(f))==dict(rows=10000,cases=count)
        assert count['OPEN']==1 and sum(count.values())==10000 and next(f,None) is None
    print({**dict(count),'structural_exclusion':[target]})

if __name__=='__main__':run(*argv[1:])
