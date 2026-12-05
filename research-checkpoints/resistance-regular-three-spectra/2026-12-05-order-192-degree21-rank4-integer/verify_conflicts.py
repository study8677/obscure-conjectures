#!/usr/bin/env python3
"""Exact conflict and integer-branch verifier; no numerical solvers."""
from certify_frames import CASES,data,constraints,det,ip,verify
from itertools import combinations
from pathlib import Path
from sys import argv
import json

LABEL='192_21_22_4'
def setup(line):
    r,n,d,e,x,y,z,l,h,S,F,mh=CASES[LABEL]
    assert r==4 and F==1 and mh==1
    G,D,V,W=B=data(LABEL,line)
    A=[[(-1)**(i+j)*det([q[:j]+q[j+1:] for k,q in enumerate(G) if k!=i])
        for j in range(r)] for i in range(r)]
    Y=[tuple(ip(v,row) for row in A) for v in V]
    off=y*z//n
    def valid(i,j):
        p=ip(Y[i],V[j])
        lb=min(0,y+z-((e if W[i] else d)+(e if W[j] else d)))-off
        if p%D or p<D*lb:return False
        highs=sum(W[:r])+W[i]+W[j]
        for a,b in combinations(range(r),2):
            g=highs-W[a]-W[b]
            if g<=1 and abs(Y[i][a]*Y[j][b]-Y[i][b]*Y[j][a])>D**2:return False
        return True
    cap=[]
    for i,v in enumerate(V):
        q=ip(Y[i],v)//D
        assert ip(Y[i],v)==D*q and q>0
        cap.append((S*q-sum(vv**2 for vv in v))//q**2)
    J0=[*range(r),*(i for i in range(r,len(V)) if cap[i]>0 and all(valid(i,j) for j in range(r)))]
    bad={(i,j) for i,j in combinations(J0[r:],2) if not valid(i,j)}
    def system(J):
        E,U,n=constraints(LABEL,B,list(range(r)),J)
        U=list(U)
        for i,j in enumerate(J):U.append(({i:1},cap[j]))
        for i in range(r,len(J)):
            a=J[i]
            for j in range(i+1,len(J)):
                b=J[j]
                if (a,b) in bad:U.append(({i:cap[b],j:cap[a]},cap[a]*cap[b]))
        return E,U,n
    return J0,bad,system

def check(line,old,supplement):
    J0,bad,system=setup(line)
    seen=set()
    def int_branch(J,E,U,n,t):
        k=t[0]
        if k=='F':return verify((E,U,n),t[1])
        if k=='PAIR':
            _,i,j,L,R=t
            assert 0<=i<len(J) and 0<=j<len(J) and (J[i],J[j]) in bad
            a=int_branch(J,E,U+[({i:1},0)],n,L)
            b=int_branch(J,E,U+[({j:1},0)],n,R)
        elif k=='INT':
            _,i,v,L,R=t
            assert type(i) is int and 0<=i<n and type(v) is int
            a=int_branch(J,E,U+[({i:1},v)],n,L)
            b=int_branch(J,E,U+[({i:-1},-v-1)],n,R)
        else:
            raise AssertionError(k)   # Do not consume an open integer tree.
        return a and b
    def rec(J,t,path):
        k=t[0]
        if k=='CLOSED':return verify(system(J),t[1])
        if k=='PAIR':
            _,a,b,L,R=t
            assert a in J and b in J and (a,b) in bad
            x=rec([j for j in J if j!=a],L,path+'0')
            y=rec([j for j in J if j!=b],R,path+'1')
            return x and y
        assert t==['OPEN']
        if path not in supplement:return False
        seen.add(path)
        E,U,n=system(J)
        return int_branch(J,E,U,n,supplement[path])
    outcome=rec(J0,old,'')
    assert seen==set(supplement)
    return outcome

def main(reduced,cases,conflicts,names):
    G=open(reduced).read().splitlines()
    left={v[0] for v in map(json.loads,open(cases)) if isinstance(v,list) and v[1]=='OPEN'}
    sel={int(x) for x in Path(names).read_text().split()}
    done=[]
    mapped={}
    for i,old_ok,t in map(json.loads,open(conflicts)):
        assert i in left and i not in mapped
        assert old_ok==check(G[i],t,{})
        mapped[i]=old_ok
        if i in sel:
            assert not old_ok
            extra={}
            for path,n,ok,u in map(json.loads,open(f'branch-{i}.jsonl')):
                assert ok is True and path not in extra
                extra[path]=u
            assert check(G[i],t,extra)
        if old_ok or i in sel:done.append(i)
    assert set(mapped)==left and sel<=left
    print('Exact closed conflict bases:',len(done),'of',len(left),'; new integer closures:',sorted(sel))
    print('Remaining retained bases:',sorted(left-set(done)))
if __name__=='__main__':main(*argv[1:])
