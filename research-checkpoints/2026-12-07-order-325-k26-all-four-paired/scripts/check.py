"""Exact replay of the remaining K2,6 profile's 0–3 paired-source exclusions."""
from pathlib import Path
from itertools import product
import json,sys,runpy
from geom import energy,eq,F
from word_search import even,evens,block,a0,ctr
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-four-c6-paired-caps'
sys.path.insert(0,str(prior/'scripts'))
Q=runpy.run_path(str(prior/'scripts/check.py'),run_name='__four_c6_replay__')
C=Q['C'];S=Q['S']
key='0,19,20,23,23,23,23'
assert Q['cert'][key][0]==79
assert S['rows'][key][1]==[6,4,'83/84',[[10],[29],[30]],1]
_,_,L,U=C['verify_counts'](key,*C['cert'][key])
assert L[10]>=34 and U[10]<112
z=json.loads((base/'certificates/summary.json').read_text())
R=F(83,84)

def matching(a,b,m):
    def dot(i,j):
        if (i<a)==(j<a):return F(1,4)+int(i==j)
        i,j=min(i,j),max(i,j)
        return F(int(i<m and j==a+i))
    G=[[dot(i,j) for j in range(a+b)]for i in range(a+b)]
    return energy(G,[F(1,2)]*(a+b))
assert all(matching(4,4,m)+F(1,6)>R for m in range(z['majority_anchor_match_min']))
assert all(matching(6,4,m)+F(1,6)>R for m in range(5))
for tail,case in product((F(-1,4),F(3,4)),range(3)):
    hs=((-F(1,4),)*3,(F(3,4),)*3,(F(3,4),-F(1,4),-F(1,4)))[case]
    d=(F(-1,4),F(3,4),F(-1,4))[case];y=[*hs,tail]
    A=[[F(int(i==j))+F(1,4)for j in range(4)]+[F(1,4),y[i]]for i in range(4)]
    A+=[[F(1,4)]*4+[F(1,2),d],y+[d,F(5,4)]]
    en=energy(A,[F(1,2)]*4+[F(0),F(1,2)])
    assert en=='notPSD' or en+F(1,6)>R
print('K2,6: zero, one, and two paired sources excluded',flush=True)

for sign,adj in product((-1,1),(0,1)):
    def spread(k):
        return eq(3,[-1]*k+[0],lambda i,j:F(1,4)if max(i,j)<k else F(int(min(i,j)==0 and adj)),[1]*k+[sign])
    assert spread(5)>R
    if sign<0:assert spread(4)>R
assert 3*28-78>=1 and 28-4*4==12
k,h=4,3
ok=[]
for mask in range(1<<(k*h)):
    def dot(i,j):
        if (i<k)==(j<k):return F(1,4)
        i,j=min(i,j),max(i,j)
        return F(-1,4)+((mask>>(i*h+j-k))&1)
    en=eq(3,[-1]*(k+h),dot)
    if en=='notPSD' or en>R:continue
    for i,j in product(range(-1,k),range(-1,h)):
        def full(g,t):
            if max(g,t)<k+h:return dot(g,t)
            return F(int(min(g,t)==i>=0 or min(g,t)==j+k and j>=0))
        v=eq(3,[-1]*(k+h)+[0],full)
        if v=='notPSD' or v>R:continue
        assert [i+1,j+1]==[0,0]
        zeros=[[u for u in range(k)if not (mask>>(u*h+t)&1)]for t in range(h)]
        assert all(len(u)==1 for u in zeros) and len({u[0]for u in zeros})==3
        ok.append(mask)
assert len(ok)==len(set(ok))==z['four_by_three_gram_patterns']
assert z['full_three_paired_foreign_adjacencies']==[0]
assert not even([a0],evens&~block(a0),4,4)
assert dict(ctr)=={int(k):v for k,v in z['failed_sign_code_nodes'].items()}
print('K2,6: three paired sources excluded by 24 Gram patterns and the exact word search')

from four_paired import replay
for sign,n,v in ((1,5,F(61,58)),(-1,3,F(67,54))):
    assert eq(4,[0]*n,lambda i,j:F(1,4),[sign]*n)==v>R
assert F(83,84)-F(1,3)==F(55,84)
assert 1320*F(5,24)==275 and 1320*F(1,24)==55
assert 1320*F(25,24)==1375 and 1320*F(1,12)**2/F(55,84)==14
assert dict(replay())==z['four_paired_negative_psd']
assert F(1,2)+2*F(1,4)>R and 3*4<34
assert (32-28)//2==2 and 34>4*8 and 16+3+6+2==27<28
print('PASS: the final K2,6 profile is excluded; the one-complete-base component family is closed')
