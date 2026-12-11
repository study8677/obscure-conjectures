#!/usr/bin/env python3
"""Exact finite arithmetic fixtures for the n-k=11 top-rank reduction."""
from hashlib import sha256
import json

rows=[]
for k in range(3,1001):
    n=k+11
    m=n+k
    candidates=[b for b in range(m//2+1) if m-b<=n]
    assert candidates==list(range(k,k+6))
    for b in candidates:
        codim=n-(m-b)
        excess=m-2*b
        assert codim==b-k and excess==11-2*codim
        if codim>=2:
            for p in range(1,excess+1):
                assert (m-p)-(n-p)==k
                assert 4<=(n-p)-k<=10
        if codim==5:
            assert excess==1
            for p in (0,1):
                extra=[1-p]+[0]*(b-1)
                assert p+sum(2+j for j in extra)==m
                assert sum(j==1 for j in extra)==1-p
                assert all(0<=j<=1 for j in extra)
        rows.append((k,b,codim,excess))
print(json.dumps({"rows":len(rows), "sha256":sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()},sort_keys=True))
