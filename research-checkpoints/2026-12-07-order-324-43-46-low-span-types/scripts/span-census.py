from collections import Counter
from itertools import combinations_with_replacement, product, combinations

DOTS=(-7,-4,-1,2,5,8)

def mat(p,q,r):
    d=512+2*p*q*r-8*(p*p+q*q+r*r)
    a=((64-r*r,q*r-8*p,p*r-8*q),
       (q*r-8*p,64-q*q,p*q-8*r),
       (p*r-8*q,p*q-8*r,64-p*p))
    return d,a

def mv(A,x):
    return tuple(sum(h*k for h,k in zip(r,x)) for r in A)

def dot(x,y):
    return sum(h*k for h,k in zip(x,y))

def census(p,q,r):
    d,a=mat(p,q,r)
    if d<=0:return None
    types=[(x,mv(a,x)) for x in product(DOTS,repeat=3)]
    types=[(x,y) for x,y in types if dot(x,y)==8*d and max(map(abs,y))<=d]
    anch={(8,p,q),(p,8,r),(q,r,8)}
    assert anch<=set(x for x,y in types)
    opts=[(x,y) for x,y in types if x not in anch]
    max_support=3
    n_cycles=Counter()
    for k in range(len(opts)+1):
        for side in combinations(opts,k):
            if all(dot(x,v) in tuple(t*d for t in DOTS[:-1]) for (x,y),(u,v) in combinations(side,2)):
                n_cycles[k+3]+=1
                max_support=max(max_support,k+3)
    return len(types),max_support,dict(n_cycles)

if __name__=='__main__':
    for p,q,r in combinations_with_replacement(DOTS[:-1],3):
        c=census(p,q,r)
        if c: print(p,q,r,*c)
