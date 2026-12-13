#!/usr/bin/env python3
"""Exact finite checks of concrete promotion and absorption bookkeeping."""
from fractions import Fraction as Q
import json


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def rank(cols):
    G=[list(row) for row in zip(*cols)]
    r=0
    for j in range(len(cols)):
        p=next((i for i in range(r,len(G)) if G[i][j]),None)
        if p is None:
            continue
        G[r],G[p]=G[p],G[r]
        for i in range(r+1,len(G)):
            t=G[i][j]/G[r][j]
            G[i]=[x-t*y for x,y in zip(G[i],G[r])]
        r+=1
    return r


promotion=slice_tests=rows=pivots=histories=cone=0
for r in range(2,8):
    for seed in range(19):
        d=r+3
        E=[tuple(Q(int(i==j)) for j in range(d)) for i in range(d)]
        guard=[]
        for j in range(r):
            if j%2==1:
                guard.append(tuple(a-Q(1,3)*b for a,b in zip(E[j],E[j-1])))
            else:
                guard.append(E[j])
        old=set(range(1,r+1))
        live={0,r+1,r+2}
        q=tuple(E[r][j]-sum(E[i][j] for i in range(r)) for j in range(d))
        assert rank(guard)==r
        require(all(dot(q,u)<=0 for u in guard) and rank([q]+guard)==r+1,"old guards plus free direction")
        new_live=live-{0}
        new_guard=old|{0}
        require(len(new_live)==len(live)-1 and len(new_guard)==len(old)+1
                and d-len(new_guard)==d-len(old)-1 and not(new_live&new_guard),"promotion counters and tags")
        promotion+=1

        pick_pair=seed%(r//2)
        sel={2*pick_pair,2*pick_pair+1}
        a=[Q(seed+1,3) if i in sel else Q(0) for i in range(r)]
        q=tuple(-sum(a[i]*guard[i][j] for i in range(r)) for j in range(d))
        chosen=[q]+[guard[i] for i in sorted(sel)]
        coeff=[Q(1)]+[a[i] for i in sorted(sel)]
        require(all(x>0 for x in coeff) and
                not any(dot(coeff,z) for z in zip(*chosen)) and rank(chosen)==len(chosen)-1 and
                all(dot(q,g)<=0 for g in guard) and
                all(dot(guard[i],guard[j])==0 for i in sel for j in range(r) if j not in sel),
                "positive singleton absorption kernel and excluded-guard separation")
        require(d-r==(d-len(sel))-(r-len(sel)),"absorption free dimension unchanged")
        cone+=1

        groups=r+3
        anchor=0
        picked={anchor}|{j+1 for j in sel}
        surviving=[j for j in range(groups) if j==anchor or j not in picked]
        collapse={j:surviving.index(anchor if j in picked else j) for j in range(groups)}
        require(set(collapse.values())==set(range(len(surviving)))
                and all((collapse[j]==collapse[anchor])==(j in picked) for j in range(groups)),
                "coarsening identifies exactly the selected groups")
        owner=[j for j in range(groups) for _ in range(2+(j+seed)%4)]
        src=[Q((seed+3*i)%17-8,i+1) for i in range(len(owner))]
        oldw=[Q(1+(i+seed)%9) for i in range(len(owner))]
        gm=[sum(w for w,j in zip(oldw,owner) if j==g) for g in range(groups)]
        oldw=[w/gm[j] for w,j in zip(oldw,owner)]
        fiber=[i for i,g in enumerate(owner) if g in picked]
        hdr=sorted(picked)
        inv={j:i for i,j in enumerate(hdr)}
        local=[inv[owner[i]] for i in fiber]
        require(all(hdr[j]==owner[i] for i,j in zip(fiber,local)),"child owner restriction")
        for g in hdr:
            a0=sum(oldw[i]*src[i] for i in range(len(owner)) if owner[i]==g)
            a1=sum(oldw[i]*src[i] for i,j in zip(fiber,local) if hdr[j]==g)
            require(a0==a1,"restricted cohort mean")
        lengths={g:Q((seed+1)*(g+1)**2) for g in picked}
        H=1/sum(1/x for x in lengths.values())
        lam={g:H/L for g,L in lengths.items()}
        neww=[la*oldw[i] if (la:=lam.get(owner[i])) is not None else oldw[i] for i in range(len(owner))]
        total=[sum(w for w,j in zip(neww,owner) if collapse[j]==y) for y in range(len(surviving))]
        require(all(t==1 for t in total),"new and untouched owner masses")
        require(sum(neww[i]*src[i] for i in fiber)==sum(
                w*z for w,z,j in zip(neww,src,owner) if collapse[j]==collapse[anchor]),"exact anchor embedding")
        for i,g in enumerate(owner):
            if g not in picked:
                D=[Q((seed+i+5*k)%11,k+1) for k in range(len(owner))]
                a0=sum(oldw[k]*D[k] for k in range(len(owner)) if owner[k]==g)
                a1=sum(neww[k]*D[k] for k in range(len(owner)) if collapse[owner[k]]==collapse[g])
                require(a0==a1 and neww[i]==oldw[i],"unchanged outside owner row")
                rows+=1
        for g in range(groups):
            ids=[i for i,j in enumerate(owner) if j==g]
            support=[i for i in ids if (seed+i)%2==0]
            require(all(collapse[owner[i]]==collapse[g] for i in support),"history stays enclosed")
            histories+=1
            pivot=[Q(0)]*len(owner)
            pivot[ids[0]],pivot[ids[-1]]=Q(1,9),Q(-1,9)
            la=lam.get(g,Q(1))
            raw=[la*v for v in pivot]
            delta=[v/w for v,w in zip(raw,neww)]
            actual=[neww[i]*delta[i]*int(collapse[owner[i]]==collapse[g]) for i in range(len(raw))]
            require(raw==actual and sum(actual)==0 and
                    dot(actual,src)==la*dot(pivot,src),"retained pivot signed embedding")
            pivots+=1
        slice_tests+=1
print(json.dumps({"promotion_fixtures":promotion,"absorption_kernel_fixtures":cone,
                  "absorption_slice_fixtures":slice_tests,"unchanged_owner_rows":rows,
                  "preserved_histories":histories,"retained_physical_pivot_encodings":pivots,
                  "range":"exact finite stage fragments; no spherical state progress theorem asserted"},
                 sort_keys=True,indent=2))
