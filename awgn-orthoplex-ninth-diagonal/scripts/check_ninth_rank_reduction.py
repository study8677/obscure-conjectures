#!/usr/bin/env python3
"""Exact finite fixture checks for the ninth-diagonal retained-rank inventory."""
from hashlib import sha256
import json

rows=[]
for k in range(3,1001):
    n=k+9
    m=n+k
    candidates=[b for b in range(m//2+1) if m-b<=n]
    assert candidates==list(range(k,k+5))
    for b in candidates:
        c=n-(m-b)
        e=m-2*b
        assert c==b-k and e==9-2*c
        if c>=2:
            for p in range(1,e+1):
                assert (m-p)-(n-p)==k
                assert 4<=(n-p)-k<=8
        if c==4:
            for p in (0,1):
                # Every allocation is a permutation of this one sorting by size.
                extra=b*[0] if p else (b-1)*[0]+[1]
                assert p+sum(2+j for j in extra)==m
                assert sum(int(j==1) for j in extra)==1-p
        rows.append((k,b,c,e))
print(json.dumps({"rows":len(rows), "sha256":sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()}))
