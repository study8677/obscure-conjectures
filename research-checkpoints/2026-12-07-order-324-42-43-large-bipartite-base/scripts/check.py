from fractions import Fraction
from itertools import combinations, product
def det(a):
    rows=[list(r) for r in a];out=Fraction(1)
    for j in range(len(rows)):
        i=next(i for i in range(j,len(rows)) if rows[i][j])
        if i!=j:rows[i],rows[j]=rows[j],rows[i];out=-out
        p=rows[j][j];out*=p
        for i in range(j+1,len(rows)):
            q=rows[i][j]/p
            rows[i]=[u-q*v for u,v in zip(rows[i],rows[j])]
    return out
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def main():
    D=[[Fraction(int(i==j)-int(j==7)) for j in range(8)] for i in range(7)]
    D.append([Fraction(2*int(j==7)) for j in range(8)])
    H=[Fraction(1,2)]*8
    E=[H,*D[1:]]
    assert abs(det(D))==2 and abs(det(E))==1
    assert all(dot(x,y).denominator==1 for x,y in product(E,repeat=2))
    assert all(dot(x,x)%2==0 for x in E)
    assert tuple(2*h-sum(d[j] for d in D[1:7])-4*D[7][j] for j,h in enumerate(H))==tuple(D[0])
    print('E8 explicit basis: determinant 1; integral even Gram')
    for r in range(2,11):
        for a in range(1,r):
            for s in range(1,r-a+1):
                t=r-a-s
                assert t+Fraction(2*a,s)<=18
    assert Fraction(188,26)>Fraction(324,45)
    assert (49//26)==1
    print('188/26 exceeds 324/45; at most one rank-26-or-more base')
if __name__=='__main__':
    main()
