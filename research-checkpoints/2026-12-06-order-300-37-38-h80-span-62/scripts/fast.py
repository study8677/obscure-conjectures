from fractions import Fraction as F
from exact import rref

def problem(A,u,mean,L,cuts):
    b,p,t,h,i,g,j,r,s,d=map(list,zip(*A));n=len(A)
    z=max(map(abs,b+[mean])) or 1
    E=[[1]*n,[F(x,z)for x in b],[F(x,L)for x in r],[F(x,L)for x in s],[F(x,L)for x in d]]
    e=[220,F(mean,z),0,0,0]
    trans=[x-y-z for x,y,z in zip(t,h,i)];U=[];k=[]
    for row,lo,hi in ((p,(10+4*u)*L,(34+4*u/5)*L),(h,10*L,34*L),
                            (i,10*L,34*L),(trans,10*L,34*L)):
        U.extend(([F(v,L)for v in row],[-F(v,L)for v in row]))
        k.extend((F(hi,L),-F(lo,L)))
    U.extend([F(x,36)for x in v] for v in zip(*g));k.extend(F(c,36)for c in cuts)
    U.extend([-F(x,36)for x in v] for v in zip(*j));k.extend(-F(c,36)for c in cuts)
    return E,e,U,k

def direct(E,e,U,k):
    n=len(E[0])
    eq=rref([a+[b]for a,b in zip(E,e)],n)
    if eq is None:return True
    piv=[next(i for i,v in enumerate(row[:n])if v) for row in eq]
    free=[i for i in range(n)if i not in piv]
    for row,b in [*zip(U,k),*(([ -int(i==j) for j in range(n)],0)for i in range(n))]:
        rhs=b-sum(row[j]*v[-1]for j,v in zip(piv,eq) if row[j])
        if rhs<0 and all(row[i]-sum(row[j]*v[i]for j,v in zip(piv,eq)if row[j])>=0 for i in free):
            return True
    return False

def verify(A,u,mean,L,cuts,dual):
    E,e,U,k=problem(A,u,mean,L,cuts)
    if dual is None:return direct(E,e,U,k)
    n=len(E);D=list(map(F,dual))
    if len(D)!=n+len(U) or any(t<0 for t in D[n:]):return False
    return sum(b*x for b,x in zip(e+k,D))<0 and all(
        sum(r[i]*x for r,x in zip(E+U,D))>=0 for i in range(len(A)))
