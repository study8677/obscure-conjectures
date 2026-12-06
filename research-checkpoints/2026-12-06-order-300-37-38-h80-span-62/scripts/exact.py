from fractions import Fraction as F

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

