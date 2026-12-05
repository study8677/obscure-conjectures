#!/usr/bin/env python3
"""Exact checker which stores only equality dual multipliers for neighborhood LPs."""
from collections import Counter
import json
from sys import argv
from certify_frames import CASES, data, constraints, verify, projection_check

def minimum_over_caps(E,U,n,K,r,certificate):
    c=[0]*n
    b=0
    used=set()
    for j,z in certificate:
        assert type(j) is int and type(z) is int and 0<=j<len(E) and j not in used
        used.add(j)
        row,rhs=E[j]
        b+=z*rhs
        for k,v in row.items():c[k]+=z*v
    assert n==(r+1)*K+r
    ub=[None]*n
    lower=[None]*n
    upper=[None]*n
    for row,h in U:
        if len(row)==1:
            (i,v),=row.items()
            assert v==1
            ub[i]=h if ub[i] is None else min(ub[i],h)
        else:
            assert len(row)==2
            i,j=sorted(row)
            assert 0<=i<K<=j<(r+1)*K and j%K==i
            if row[i]==1:
                assert row[j]==-1
                lower[j]=-h if lower[j] is None else max(lower[j],-h)
            else:
                assert row[i]==-1 and row[j]==1
                upper[j]=h if upper[j] is None else min(upper[j],h)
    assert all(x is not None for x in ub)
    if min(ub)<0:return True  # The nonnegative box is empty.
    total=sum(min(0,c[j])*ub[j] for j in range((r+1)*K,n))
    for i in range(K):
        lo,hi=0,ub[i]
        breaks=[]
        ys=[]
        for j in range(i+K,(r+1)*K,K):
            a,d=lower[j],upper[j]
            if a is not None:
                hi=min(hi,ub[j]-a)
                breaks.append(-a)
            if d is not None:
                lo=max(lo,-d)
                breaks.append(ub[j]-d)
            if a is not None and d is not None and a>d:return True
            ys.append((c[j],ub[j],a,d))
        if lo>hi:return True
        X=[lo,hi]+[v for v in breaks if lo<=v<=hi]
        val=None
        for x in X:
            z=c[i]*x
            for cj,uj,a,d in ys:
                if cj>=0:z+=cj*(0 if a is None else max(0,x+a))
                else:z+=cj*(uj if d is None else min(uj,x+d))
            val=z if val is None else min(val,z)
        total+=val
    return total>b

def run(label,path,mode,ledger):
    cnt=Counter();n=0;cls=CASES[label][0]
    with open(ledger) as lines:
        for i,line in enumerate(open(path)):
            n=i+1
            loaded=json.loads(next(lines))
            j,k,v=loaded
            assert j==i
            z=data(label,line)
            if mode=='pack' and k=='N':
                E,U,m=constraints(label,z,list(range(cls)))
                assert verify((E,U,m),v)
                t=[(j,w) for j,w in v if j<len(E)]
                assert minimum_over_caps(E,U,m,len(z[2]),cls,t)
                k,v='M',t
            elif k=='M':
                E,U,m=constraints(label,z,list(range(cls)))
                assert minimum_over_caps(E,U,m,len(z[2]),cls,v)
            elif k=='F':
                assert verify(constraints(label,z),v)
            elif k=='P':
                assert projection_check(label,z,v)
            else:
                raise AssertionError(k)
            if mode=='pack':
                print(json.dumps([j,k,v],separators=(',',':')))
            cnt[k]+=1
        summary={'cases':dict(cnt),'rows':n}
        original=json.loads(next(lines))
        if mode=='pack':
            tmp=dict(cnt)
            if 'M' in tmp:tmp['N']=tmp.pop('M')
            assert original=={'cases':tmp,'rows':n}
            print(json.dumps(summary,separators=(',',':')))
        else:
            assert original==summary
            print(summary)
        assert next(lines,None) is None

if __name__=='__main__':
    run(*argv[1:])
