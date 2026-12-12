#!/usr/bin/env python3
"""Enumerate exact local-color orbit signatures, not coefficient recurrences."""
from functools import cache
import json
from pathlib import Path

@cache
def trees(n):
    if n==0: return ()
    return tuple(sorted({(a,b) for i in range(n) for a in forests(i)
                        for b in forests(n-1-i) if a<=b}))

@cache
def forests(n):
    if n==0: return ((),)
    codes=[(i,x) for i in range(1,n+1) for x in trees(i)]
    def fill(remainder,start=0):
        if remainder==0:
            yield ()
            return
        for i in range(start,len(codes)):
            size,signature=codes[i]
            if size>remainder: break
            for tail in fill(remainder-size,i):
                yield (signature,)+tail
    return tuple(sorted({tuple(sorted(f)) for f in fill(n)}))

if __name__=='__main__':
    t=[0]+[len(trees(n)) for n in range(1,11)]
    f=[len(forests(n)) for n in range(11)]
    assert t==[0,1,1,3,7,21,60,189,595,1948,6455]
    assert f==[1,1,2,5,13,37,111,345,1105,3624,12099]
    drops=[n for n in range(2,10) if t[n+1]*t[n-1]<t[n]**2]
    print('trees',t)
    print('forests',f)
    print('tree drop indices',drops)
    assert drops==[3,5,7]
    cert=Path(__file__).resolve().parent.parent/'certificates'/'counts.json'
    assert json.loads(cert.read_text())==dict(orders=list(range(11)),tree_counts=t,forest_counts=f,drop_center_indices=drops)
    print('Exact orbit counts match the certificate.')
