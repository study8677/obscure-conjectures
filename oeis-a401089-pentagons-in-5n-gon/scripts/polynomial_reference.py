"""Uncompressed monic polynomial long division over the integers."""
from functools import lru_cache

def divide(f,g):
    f=list(f)
    result=[0]*max(0,len(f)-len(g)+1)
    for i in range(len(result)-1,-1,-1):
        x=f[i+len(g)-1]
        result[i]=x
        if x:
            for j,a in enumerate(g):
                f[i+j]-=x*a
    return result,f

@lru_cache(None)
def cyclo(n):
    f=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            f,r=divide(f,cyclo(d))
            assert not any(r)
    assert f[-1]==1
    return f

