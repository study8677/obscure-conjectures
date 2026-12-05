import sys,json
from math import isqrt
from itertools import product
from collections import Counter
from certify_frames import det,ip,constraints,verify
from compact_frames import minimum_over_caps
from lattice_groups_2122_rank5 import supports
C='192_21_22_5';r=5
def prep(line):
    G,D,V,W,Y,_,ma=supports(line,True)
    AA=[[(-1)**(i+j)*det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i])
         for j in range(r)] for i in range(r)]
    NN=[tuple(ip(v,row) for row in AA) for v in V]
    cap=[]
    for j,v in enumerate(V):
        q=8 if W[j] else 4
        c=240*q-sum(a*a for a in v)
        if c<0:return (G,D,V,W),[]
        cap.append(c//(q*q))
    qs=[G[i][i] for i in range(r)]
    candidates=[]
    for p in product(*(range(-isqrt((61*q-1)//60),isqrt((61*q-1)//60)+1) for q in qs)):
        if not any(p) or next(x for x in p if x)<0:continue
        a=tuple(ip(p,row) for row in AA)
        if 60*ip(a,p)>=61*D:continue
        hit={i for i,w in enumerate(NN) if abs(ip(p,w))==2*D and (i<r or cap[i])}
        if hit:candidates.append((p,hit))
    out=set()
    for H in ma:
        J=[j for j in range(len(V)) if (j<r or cap[j]) and Y[j] in H]
        lows={j for j in J if not W[j]}
        bad=set()
        for p,hits in candidates:
            if not hits.isdisjoint(lows):continue
            if any(ip(p,a)%D for a in H):continue
            bad.update(hits)
        if any(j<r for j in bad):continue
        J=[j for j in J if j not in bad]
        if sum(cap[j] for j in J if not W[j])<84-sum(1-w for w in W[:r]):continue
        if sum(cap[j] for j in J if W[j])<108-sum(W[:r]):continue
        out.add(tuple(J))
    return (G,D,V,W),sorted(out)
from itertools import zip_longest
def replay(source,ledger,expect_closed=True):
    examined=0
    closed=0
    with open(source) as raw,open(ledger) as certs:
        for t,u in zip_longest(raw,certs):
            assert t is not None and u is not None
            index,line=t.split('\t',1)
            n,result=json.loads(u)
            assert int(index)==n
            examined+=1
            if result is None:
                assert not expect_closed
                continue
            B,groups=prep(line)
            assert len(result)==len(groups) and [tuple(a[0]) for a in result]==groups
            for J,mode,pr in result:
                if mode=='F':
                    assert verify(constraints(C,B,state=J),pr)
                else:
                    assert mode=='M'
                    E,U,m=constraints(C,B,list(range(r)),J)
                    assert minimum_over_caps(E,U,m,len(J),r,pr)
            closed+=1
    print(examined,closed)
if __name__=='__main__':replay(*sys.argv[1:])
