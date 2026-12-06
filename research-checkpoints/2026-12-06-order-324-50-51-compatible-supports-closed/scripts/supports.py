from rank_three_compat import cliques
from itertools import permutations
def orbit_reps(T,mo):
    # A change in anchor numbering may not change either the Gram or its degree types.
    ty,p,S,E,e,L,U=mo
    t=T;n,l,h,a,b,c,*_=t
    from math import gcd
    div=gcd(n,b*c)
    d=[(n*(x*x+(1-b-c)*x+b*c)-b*c)//div for x in (l,h)]
    p0,p1,p2=p
    x,y,z=map(d.__getitem__,ty)
    M=((x,p0,p1),(p0,y,p2),(p1,p2,z))
    perms=[k for k in permutations(range(3))
           if all(ty[i]==ty[k[i]] for i in range(3))
           and all(M[i][j]==M[k[i]][k[j]] for i in range(3) for j in range(3))]
    ids={x:i for i,x in enumerate(S)}
    action=[[ids[(x[0],*(x[j+1] for j in k))] for x in S] for k in perms]
    C=set(cliques(T,ty,p,S,L))
    out=[]
    for m in sorted(C):
        if m not in C: continue
        out.append(m)
        orbit={tuple(sorted(p[i] for i in m)) for p in action}
        assert orbit<=C
        C-=orbit
    return out
