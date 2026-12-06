from fractions import Fraction as F
from itertools import combinations

def rref(rows,n):
    a=[list(map(F,r)) for r in rows];k=0
    for j in range(n):
        i=next((i for i in range(k,len(a)) if a[i][j]),None)
        if i is None:continue
        a[k],a[i]=a[i],a[k]
        x=a[k][j];a[k]=[y/x for y in a[k]]
        for i in range(len(a)):
            if i!=k and (x:=a[i][j]):a[i]=[y-x*z for y,z in zip(a[i],a[k])]
        k+=1
    if any(a[i][-1] for i in range(k,len(a))):return None
    return a[:k]

def feasible(A,u,mean,L,cut):
    b,p,t,h,g,j,r,s=map(list,zip(*A));n=len(A)
    eq=rref([[1]*n+[220],b+[mean],r+[0],s+[0]],n)
    if eq is None:return False,0
    trans=[x-y for x,y in zip(t,h)]
    upper=[]
    for row,lo,hi in ((p,(10+4*u)*L,(34+4*u/5)*L),(h,10*L,34*L),(trans,10*L,34*L)):
        upper.extend((row+[hi],[-v for v in row]+[-lo]))
    upper.extend((g+[cut],[-v for v in j]+[-cut]))
    upper.extend([-int(i==j)for j in range(n)]+[0] for i in range(n))
    c=0
    for C in combinations(upper,n-len(eq)):
        c+=1
        A0=rref(eq+list(C),n)
        if A0 is None or len(A0)!=n:continue
        x=[r[-1]for r in A0]
        if all(sum(v*y for v,y in zip(row,x))<=row[-1]for row in upper):return True,c
    return False,c
