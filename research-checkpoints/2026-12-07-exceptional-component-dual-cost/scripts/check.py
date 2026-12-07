from fractions import Fraction as F
from itertools import product

def inverse(A):
    n=len(A)
    M=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for col in range(n):
        idx=next(i for i in range(col,n) if M[i][col])
        M[idx],M[col]=M[col],M[idx]
        val=M[col][col]
        M[col]=[x/val for x in M[col]]
        for i in range(n):
            if i!=col:
                f=M[i][col]
                M[i]=[x-f*y for x,y in zip(M[i],M[col])]
    return [row[n:] for row in M]

for n,threshold in [(6,F(4,3)),(7,F(3,2))]:
    edges={(0,1),(0,2),(2,3),(0,4)}|{(j,j+1) for j in range(4,n-1)}
    A=[[2 if i==j else -int(tuple(sorted((i,j))) in edges) for j in range(n)] for i in range(n)]
    D=inverse(A)
    vals=[sum(a*b*D[i][j] for i,a in enumerate(x) for j,b in enumerate(x) if a and b)
          for x in product((-1,0,1),repeat=n) if any(x)]
    assert min(vals)==threshold and 2*threshold<4
    print(n,len(vals),threshold)
assert F(21)/F(4,3)<F(56,3) and F(28)/F(3,2)==F(56,3)
print('Exceptional components have at most 56/3 vertices per unit normalized cost.')
