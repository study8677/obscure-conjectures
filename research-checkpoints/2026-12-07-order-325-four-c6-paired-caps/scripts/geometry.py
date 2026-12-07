"""Exact arithmetic for the K2,8 four-C6 pure/paired occupancy reduction."""
from fractions import Fraction as F
from itertools import product

def quadratic(G,c):
    n=len(c);A=[[*row,y]for row,y in zip(G,c,strict=True)]
    for k in range(n):
        d=A[k][k];assert d>0
        A[k]=[x/d for x in A[k]]
        for i in range(n):
            if i!=k:
                t=A[i][k];A[i]=[x-t*y for x,y in zip(A[i],A[k],strict=True)]
    return sum(x*a[-1]for x,a in zip(c,A,strict=True))

def get(n,locs,edges=None,sg=None):
    k=len(locs)
    def dot(i,j):
        if max(i,j)<n:return F(7,20)if i==j else F(1,10)
        if min(i,j)>=n:
            if i==j:return F(5,4)
            if edges is not None:return F(edges)
            return F(1,4)if locs[i-n]==locs[j-n] else F(0)
        j1=max(i,j)-n
        return F(1 if sg is None else sg[j1],4) if min(i,j)==locs[j1] else F(0)
    A=[[dot(i,j)for j in range(n+k)]for i in range(n+k)]
    return quadratic(A,[F(3,10)]*n+[F(1,2)]*k)

def check():
    R=F(781,840)
    assert F(11,12)<R<F(14,15)<F(19,20)
    assert min(get(n,(0,-1),0,(-1,1))for n in (1,2,3))==F(14,15)>R
    assert get(4,(0,1),0,(-1,1))==F(151,140)>R
    assert get(4,(0,1),1,(-1,1))==F(23,20)>R
    assert get(4,(0,1),0,(-1,-1))==F(44,35)>R
    # Distinct same-parity exterior vectors have dot 1/4, and each
    # equal-vector class has size <=4 by the Hamming distance sum.
    assert 4*10>6*(25//4)
    assert F(1,2)/R-F(5,4)>-F(3,4)
    assert [get(0,(-1,)*n)for n in range(1,5)]==[F(n,n+4)for n in range(1,5)]
    # One paired source: choose two pure anchors in different unpaired
    # sources, then two distinct same-parity classes in the third.
    assert 28-2*8>2*4 and F(9,35)+F(2,5)+F(1,3)>R
    # Two paired sources: one pure anchor then two foreign nonneighbors.
    assert 28-8>2*4 and F(2,5)+F(1,5)+F(1,3)>R
    # Three paired sources: 28 pure labels in the fourth, four classes.
    assert 28//2>3*4 and F(27,55)+F(1,2)>R
    # In the four-paired case project off the paired vectors. Their
    # Gram matrix is (1/4)I+(1/10)J, with inverse below.
    J=[[4*int(i==j)-F(8,13)for j in range(4)]for i in range(4)]
    M=[[F(1,4)*int(i==j)+F(1,10)for j in range(4)]for i in range(4)]
    assert all(sum(J[i][a]*M[a][j]for a in range(4))==int(i==j)for i,j in product(range(4),repeat=2))
    d=F(5,4)-J[0][0]/16;x=1-J[0][1]/16
    assert 2*x*x/d-d+J[0][0]/16>F(1,4)
    assert get(4,(0,0,1))==get(4,(0,1,2))==F(138,145)>R
    assert 9-4>4 and 30-3*8==6
    # With two classes in each of three groups, every cross pairing is
    # a partial matching. If there is no independent transversal, all
    # three matchings must be perfect and have consistent labels.
    pairs=[(i,j)for i,j in product(range(2),repeat=2)]
    matches=[set()]+[{p}for p in pairs]+[{(0,0),(1,1)},{(0,1),(1,0)}]
    tight=[]
    for a,b,c in product(matches,repeat=3):
        if not any((i,j)not in a and (i,k)not in b and (j,k)not in c
                   for i,j,k in product(range(2),repeat=3)):
            assert len(a)==len(b)==len(c)==2
            assert all((j,k)in c for i,j in a for i1,k in b if i==i1)
            tight.append((a,b,c))
    assert len(tight)==4
    print('K2,8 four-C6 occupancy: 4 paired sources, 2 pure exterior classes/source, consistent cross matching')
