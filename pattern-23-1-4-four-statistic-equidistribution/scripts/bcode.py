#!/usr/bin/env python3
"""Baril--Vajnovszki bcode on the inverse permutation (Hossain's beta)."""

def beta(p):
    """One-based permutation. Decode using Definition 1 label operations."""
    n=len(p)
    inv=[0]*n
    for i,x in enumerate(p,1): inv[x-1]=i
    blocks=[(0,n)]
    labels=[0]
    out=[]
    for i,x in enumerate(inv,1):
        k=next(k for k,(lo,hi) in enumerate(blocks) if lo<=x<=hi)
        lo,hi=blocks[k]
        out.append(labels[k])
        blocks[k:k+1]=([(x+1,hi)] if x<hi else [])+([(lo,x-1)] if lo<x else [])
        if x==hi: del labels[k]
        if lo<x: labels.append(i)
        else: labels[-1]=i
    return tuple(out)

def av_p(p):
    for i,(a,b) in enumerate(zip(p,p[1:])):
        if a<b:
            low=False
            for x in p[i+2:]:
                if x<a: low=True
                if low and x>b: return False
    return True

def av_i(e):
    seen=set()
    lower=0
    for x in e:
        if x<lower: return False
        if x in seen: lower=x
        seen.add(x)
    return True

def signature(e):
    z=tuple(i+1 for i,x in enumerate(e) if x==0)
    m=tuple(i+1 for i,x in enumerate(e) if x==i)
    r=tuple(i+1 for i,x in enumerate(e) if all(x<y for y in e[i+1:]))
    b=tuple(i+1 for i,x in enumerate(e) if x in e[i+1:])
    return z,m,r,b

def verify(bound):
    from collections import Counter
    from itertools import permutations
    from math import factorial
    first={}
    for n in range(1,bound+1):
        got=set()
        mismatch=[[],[]]
        for p in permutations(range(1,n+1)):
            q=beta(p)
            assert all(0<=x<=i for i,x in enumerate(q)), (p,q)
            assert q not in got, (p,q)
            got.add(q)
            z,m,r,b=signature(q)
            assert set(z)=={x for i,x in enumerate(p) if all(x<y for y in p[i+1:])}
            assert set(m)=={x for i,x in enumerate(p) if all(x<y for y in p[:i])}
            assert set(r)=={x for i,x in enumerate(p) if all(x>y for y in p[i+1:])}
            assert set(b)=={x for x,y in zip(p,p[1:]) if x<y}
            a,c=av_p(p),av_i(q)
            if a!=c: mismatch[int(c)].append((p,q))
        assert len(got)==factorial(n)
        print(f'n={n} mismatches {tuple(map(len,mismatch))}',flush=True)
        for name,key in [
            ('multiset+counts',lambda e:(tuple(sorted(e)),tuple(map(len,signature(e)[:3])))),
            ('multiset',lambda e:tuple(sorted(e))),
            ('record_sets+rep',lambda e:(signature(e)[:3],len(signature(e)[3]))),
            ('zero,max sets+rmin,rep counts',lambda e:(signature(e)[:2],tuple(map(len,signature(e)[2:])))),
            ('zero set+counts',lambda e:(signature(e)[0],tuple(map(len,signature(e)[1:])))),
            ('max set+counts',lambda e:(signature(e)[1],tuple(map(len,(signature(e)[0],)+signature(e)[2:])))),
            ('rmin set+counts',lambda e:(signature(e)[2],tuple(map(len,signature(e)[:2]+(signature(e)[3],))))),
            ('all_counts',lambda e:tuple(map(len,signature(e)))),
        ]:
            H,J=(Counter(key(e) for p,e in pairs) for pairs in mismatch)
            if H!=J and name not in first:
                first[name]=n
                k=next(iter((H-J) or (J-H)))
                print(f'  FIRST DIFF {name} {k!r} {H[k]} {J[k]}')
                for pairs in mismatch:
                    print('   ',next(((p,e) for p,e in pairs if key(e)==k),None))
        if n>=2:
            assert not ('all_counts' in first)
if __name__=='__main__':
    from sys import argv
    assert beta((7,2,6,8,3,1,5,4))==(0,1,1,0,2,3,6,3)
    verify(int(argv[1]) if len(argv)>1 else 8)
