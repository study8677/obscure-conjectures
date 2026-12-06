from fractions import Fraction as F
from itertools import combinations_with_replacement,product
from math import comb
from pathlib import Path
import re

def modes(file):
    return {tuple(map(int,m.groups())) for m in re.finditer(r'^ordinary unresolved (\d+) (\d+) (\d+)$',Path(file).read_text(),re.M)}
ordinary=modes('certificates/ordinary.txt')
narrow=modes('certificates/bipartite.txt')
assert ordinary=={(7,2,15),(9,1,14),(9,2,13),(9,7,8),(11,1,12),(11,6,7)}
assert narrow==ordinary-{(9,7,8),(11,6,7)}
assert 'attachments [(9, 15, 4), (9, 15, 5), (9, 15, 6), (9, 15, 7), (11, 13, 2), (11, 13, 3), (11, 13, 4), (11, 13, 5), (11, 13, 6)]' in Path('certificates/bipartite.txt').read_text()

n,d,h,a,b,c=288,21,22,2,18,24
z=F(b*c,n)
q=lambda x:x*x+(1-b-c)*x+b*c-z
D,DL=q(h),q(d)
W=max(i for i in range(d) if (i-(d+h-b-c+z))**2<=D*DL)
mixed_nonedge=max(i for i in range(d+1) if (i-z)**2<=D*DL)
NH=int(D+2*h-b-c+z)
delta=D+d+h-b-c+z-W
assert (W,mixed_nonedge,NH,D,delta)==(13,12,16,F(25,2),2)

def allowed(J):
    # For r<J a nonselected high has codegree at least r; the mixed nonedge cap is 12.
    return [r for r in range(1,min(J,W+1)+1) if (r==J or r<=mixed_nonedge) and F(r)-F(r*r,J+1)<=3]

def ledger(J,overlaps):
    # overlaps lists how many low common neighbors the marked high shares with each other high.
    k=23-J
    T=(327-k)//2
    R=sum(overlaps); E=T-comb(J-1,2)-R
    total_r=R+k
    feasible=set()
    for rs in combinations_with_replacement(allowed(J),k):
        if sum(rs)!=total_r:continue
        dense=[r for r in rs if r>=5];s=len(dense);t=k-s
        db=sum(W+1-r for r in dense)
        upper=min(comb(k,2),comb(t,2)+(db+min(db,s*t))//2)
        if E==comb(k,2) and any(W+1-r<k-1 for r in rs):continue
        if upper>=E:feasible.add((s,sum(dense),sum(rs)-sum(dense)))
    print('clique',J,'one-low',R,'two-low',E,'local types',sorted(feasible))
    return feasible

assert a*D-11*delta==3
assert 2*(12-3)>12
assert ledger(12,[NH-(12-2)]*11)=={(6,57,20),(7,63,14),(7,64,13)}
# Mark types A,B,C have six densers, with excess above 9 partitioned 1+1+1, 1+2, or 3.
# Y and Z have seven densers; Z has one size-10 dense low.
local=[]
for b,c,y,A in product((0,11),(0,12),range(13),range(13)):
    z=12-A-b-c-y
    if z<0:continue
    e10=3*A+b+z
    e9=3*A+4*b+5*c+7*y+6*z
    if e10%10==0 and e9%9==0:
        local.append((A,b,c,y,z,e10//10))
assert local==[(9,0,0,0,3,3),(2,0,0,6,4,1)]
for A,b,c,y,z,n10 in local:
    if A and n10<3:
        print('K12 impossible: one size-10 low cannot fill a three-size-10 mark')
    else:
        assert (A,b,c,y,z,n10)==(9,0,0,0,3,3)
        assert comb(5,2)+(6*14-57)==37
        assert comb(4,2)+(7*14-64+7*4)//2==37
        assert 2*(9-z)>A
        print('K12 impossible: forced dense edges at a seven-dense mark contradict six-dense marks')

assert a*D-9*delta==7 and 14-7==7
assert not ledger(14,[4]*13)
assert not ledger(14,[4]*6+[3]*7)
print('K14 impossible in either projector partition')

assert not [(i,j) for i in range(72//13+1) for j in range(72//15+1) if 13*i+15*j==72]
print('72 is not a sum of 13- and 15-vertex host contributions')
print('EXCLUDED')
