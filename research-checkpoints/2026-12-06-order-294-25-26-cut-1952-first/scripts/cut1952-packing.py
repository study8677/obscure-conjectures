"""Exact lower rank packing conditional on the established component inventory."""
from collections import defaultdict
from itertools import product
from math import ceil
def partitions(q):
    # (mixed-degree twenty count, used mixed-degree eighteen, rank)
    for x,y,z,w in product(range(q//7+1),range(q//9+1),range(q//10+1),range(q//12+1)):
        if 7*x+9*y+10*z+12*w==q:
            yield 3*y,7*x+6*y+5*z+6*w
def r18(n):
    for s in range(1+n//9):
        for j in (0,*range(2,1+n//8)):
            e=n-9*s-8*j
            if e>=0 and e%10==0:
                yield 9*s+5*j-j//2+6*(e//10)
def bounds(C,q):
    z=(376156-189*C)//56
    A=(18*122-C)//2;B=(C-16*122)//2
    answer=defaultdict(list)
    for u in range(z//13+1):
        for w in (0,*range(2,1+z//12)):
            g=13*u+12*w; b=B+g-2*q; a=A+q-2*g
            if g+q>z or b<0 or a<0 or a%11:continue
            rg=13*u+7*w-w//2+a
            for bq,rq in partitions(q):
                answer[g].extend(rg+rq+r for r in r18(b-bq) if b>=bq)
    return {k:min(v,default=1000)for k,v in sorted(answer.items())}
def cases(C):
    return {q:g for q in range(19) if (g:={x:r for x,r in bounds(C,q).items()if r<=85})}
if __name__ == "__main__":
    C=1952
    M=(376156-189*C)//56
    Q=(M+(C-16*122)//2)//3
    assert (M,Q)==(129,43)
    S={(q,g):r for q in range(Q+1) for g,r in bounds(C,q).items() if r<=85}
    assert S=={(0,61):78,(9,60):77,(20,60):77,(22,72):74,(24,73):76,(26,74):85,(35,73):83,(37,74):85}
    print("eight exact high-histogram rank cases",sorted(S.items()))
