from math import gcd,lcm,ceil
from fractions import Fraction as Q

def scale_rows(A,b):
    factors=[lcm(*(x.denominator for x in col)) for col in zip(*A,strict=True)]
    M=[tuple(int(x*k) for x,k in zip(a,factors,strict=True)) for a in A]
    return M,[x*k for x,k in zip(b,factors,strict=True)],factors

def lattice(A,b,d,lo,up,I):
    # All coefficients are integers. Actual x_i = lo_i+y_i on active columns.
    shift=[0]*len(b)
    g=[0]*len(b)
    for v,i in zip(A,I,strict=True):
        if lo[i]:
            shift=[s+lo[i]*a for s,a in zip(shift,v,strict=True)]
        if up[i]>lo[i]:
            g=[gcd(k,a) for k,a in zip(g,v,strict=True)]
    out=[]
    for j,(r,s,k) in enumerate(zip(b,shift,g,strict=True)):
        u=r-s
        if not k:
            if (j<d and u) or (j>=d and u>0):return None,j
            out.append(r)
        elif j<d:
            if u%k:return None,j
            out.append(r)
        else:
            out.append(s+k*ceil(Q(u,k) if type(u) is int else u/k))
    return out,None
