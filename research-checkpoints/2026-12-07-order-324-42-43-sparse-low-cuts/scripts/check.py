from fractions import Fraction
from itertools import combinations, product
def main():
    assert all(m*(v-m)>3*v for v in range(27,51) for m in (4,5,6))
    assert all(4*(v-m)>3*v for v in range(27,51) for m in range(4))
    fixtures=0
    for n in range(1,7):
        for z in product(range(-2,3),repeat=n):
            mean=Fraction(sum(z),n)
            left=sum((u-v)**2 for u,v in combinations(z,2))
            assert left==n*sum((u-mean)**2 for u in z)
            mode=max(z.count(i) for i in set(z))
            assert 2*sum(u!=v for u,v in combinations(z,2))>=n*(n-mode)
            fixtures+=1
    assert fixtures==19530
    print('24 host orders checked; at most 3 nonmodal locations')
    print(fixtures,'independent integer variance fixtures passed')
if __name__=='__main__':
    main()
