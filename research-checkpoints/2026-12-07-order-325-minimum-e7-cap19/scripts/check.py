from fixture import *
from gauss import invert
from math import lcm
from itertools import combinations
full=(1<<27)-1
def mask(J):return sum(1<<j for j in J)
adj=[mask(j for j,x in enumerate(row) if x==1)for row in G]
eligible=[]
for s in (6,7):
    q=[]
    for J in combinations(range(27),s):
        S=mask(J);v=0
        for i in J:v^=adj[i]
        if not v&~S:q.append((J,S))
    print("parity",s,len(q),flush=True)
    eligible+=q
bases=[]; defect=set(); evaluations=set()
common={(0,)*27,(1,)*27,*G,*(tuple(1-x for x in row)for row in G)}
for J,A0 in eligible:
    if any(not A0&M for M in bases):continue
    B0=[]
    for i in range(27):
        if A0>>i&1:continue
        T=B0+[i]
        inv=invert([[G[j][k]for k in T]for j in T])
        if inv is not None:
            B0=T
            if len(T)==7:break
    assert len(B0)==7
    bases.append(mask(B0))
    u=lcm(*(x.denominator for row in inv for x in row))
    N=[[int(u*x)for x in row]for row in inv]
    D=[[sum(G[i][B0[j]]*N[j][k]for j in range(7))for k in range(7)]for i in range(27)]
    for bits in range(128):
        S=[i for i in range(7)if bits>>i&1]
        if sum(N[i][j]for i in S for j in S)>3*u:continue
        z=tuple(sum(row[j]for j in S)for row in D)
        off=mask(i for i,x in enumerate(z) if x not in (0,u))
        if off.bit_count()>7:continue
        vals=tuple(F(x,u)for x in z)
        evaluations.add(vals)
        if vals not in common:defect.add(off)
print("bases",len(bases),"evaluations",len(evaluations), "defect",len(defect),flush=True)
assert all(all(mm&~off for mm in defect)for _,off in eligible)
assert len(bases)==577 and len(evaluations)==123 and len(defect)==67
assert len(eligible)==4752+13662
for M in (35,39):
    for j in (6,7):
        assert 3*M-2*(27-j)>12+4*j
print("standard projections only; exact scalar budgets exclude both sizes")
