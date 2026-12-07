from fixture import *
from gauss import invert
from math import lcm

def mask(J):return sum(1<<j for j in J)

ADJ=[mask(j for j,x in enumerate(row) if x==1)for row in G]
STANDARD={(0,)*27,(1,)*27,*G,*(tuple(1-x for x in row)for row in G)}

def parity_omissions(s):
    for J in combinations(range(27),s):
        om=mask(J); t=0
        for i in J:t^=ADJ[i]
        if not t&~om: yield J,om

def projections(s):
    eligible=list(parity_omissions(s))
    bases=[]; evaluations=set(); norms={}
    for J,om in eligible:
        if any(not om&B for B in bases):continue
        B=[]
        for i in range(27):
            if om>>i&1:continue
            C=B+[i]
            inv=invert([[G[j][k]for k in C]for j in C])
            if inv is not None:
                B=C
                if len(C)==7:break
        if len(B)<7:continue
        bases.append(mask(B))
        den=lcm(*(v.denominator for row in inv for v in row))
        num=[[int(den*v)for v in row]for row in inv]
        E=[[sum(G[i][B[j]]*num[j][k]for j in range(7))for k in range(7)]for i in range(27)]
        for bits in range(128):
            S=[i for i in range(7)if bits>>i&1]
            norm=sum(num[i][j]for i in S for j in S)
            if norm>3*den:continue
            z=tuple(sum(row[j]for j in S)for row in E)
            if sum(x not in (0,den) for x in z)>s:continue
            vals=tuple(F(x,den) for x in z)
            evaluations.add(vals)
            norms[vals]=F(norm,den)
    defects=[(mask(i for i,x in enumerate(z)if x not in (0,1)),z)
            for z in evaluations if z not in STANDARD]
    rank_count,om_count=0,0
    special=set()
    for _,om in eligible:
        if not any(not om&B for B in bases):continue
        rank_count+=1
        applicable=[z for d,z in defects if not d&~om]
        if applicable:om_count+=1
        for z in applicable:
            assert sum(z)<=0
            special.add((norms[z],sum(z)/18))
    for M in (35,39):
        assert 3*M-2*(27-s)>12+4*s
    return len(eligible),rank_count,len(bases),len(evaluations),om_count,special

a=projections(8)
assert a==(34155,34155,695,123,0,set()),a
print(8,*a[:5],"no applicable nonstandard evaluations")
b=projections(9)
assert b==(73920,73920,1323,128,1800,{(F(2),F(0))}),b
print(9,*b[:5],"applicable nonstandard evaluations all have P dot zero")
