"""Replay prior host budgets and verify the smaller-side-five gauge screen."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
import json,runpy
base=Path(__file__).resolve().parents[1]
old=base.parent/'2026-12-07-order-324-42-43-host-side-four-or-five'
Q=runpy.run_path(str(old/'scripts/check.py'),run_name='__host_replay__')
dp=Q['dp']
t=5
shape=[];shape3=[]
for s in range(22,46):
    v=s+t
    for p in range(2):
        cap=min(t*(s-(s-p)%2),s*(t-(t-p)%2))
        for N in range(v-1,min(188,cap)+1):
            if N%2!=s*p%2 or N%2!=t*p%2:continue
            q=F(s*t,v)
            if q+dp[50-v].get(188-N,10**9)<=F(36,5):shape.append((s,N,p))
            if v<=49 and q+dp[49-v].get(188-N,10**9)<=F(36,5):shape3.append((s,N,p))
assert len(shape)==102 and len(shape3)==83
assert min(s for s,_,_ in shape)>=23
three=[];few=[];before=[];parts=[]
for s,N,p in shape3:
    D=F(36,5)-F(s+20,9)
    assert F(4*s+5,9)>F(36,5) and s>F(36,5) and 0<D<F(36,5)
    slack=F(147)-2*s-85-F(40,9)*D
    if slack>=0:three.append([s,N,slack//2])
for s,N,p in shape:
    d=5*s-N
    a_max=d//4 if p else 0
    assert s-a_max>=2
    for k in range(13,(47+2*N)//(s-5)+1):
        if k==13 and (k-5)*(s-a_max)>136:continue
        before.append([s,N,k])
        if k!=14:few.append([s,N,k]);continue
        assert p==1 and d%2==0 and d//2<=3
        assert N>4*s+1
        slack=47+2*N-14*(s-5);y=31-s
        minus_possible=a_max>0 and slack>=2
        Ds=[u for u in combinations_with_replacement(range(0,d+1,2),5)if sum(u)==d]
        ok=[]
        for k0 in range(1,7):
            for cc in combinations_with_replacement(range(1,11),k0):
                if sum(cc)!=s:continue
                if sum(c*(10-c)for c in cc)>slack+5*y:continue
                if not any(sum(c*max(0,10-c-sum((y+a)//c for a in u))for c in cc if c>d)<=slack for u in Ds):
                    continue
                ok.append(cc)
        parts.append([s,N,len(ok)])
        if minus_possible or ok:few.append([s,N,k])
Z=json.loads((base/'certificates/survivors.json').read_text())
assert Z=={'three_mark':three,'at_most_two':few,'at_most_two_before_clusters':before,'positive_mark_partition_counts':parts}
print('Three-mark host triples retained',three)
print('At-most-two-mark (s,N,k) retained',few)
print('PASS: five-side branches reduced but the order-324 row remains open')
