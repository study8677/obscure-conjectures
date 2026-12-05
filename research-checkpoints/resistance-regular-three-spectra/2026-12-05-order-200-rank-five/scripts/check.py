"""Exact root-slice and triangle bounds for the order-200 rank-five exclusion."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, isqrt, lcm, ceil
import json

def inverse(A):
    n=len(A)
    M=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    det=F(1)
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i])
        if j!=i:M[i],M[j]=M[j],M[i];det=-det
        p=M[i][i];det*=p
        M[i]=[v/p for v in M[i]]
        for k in range(n):
            if k!=i and M[k][i]:
                c=M[k][i]
                M[k]=[x-c*y for x,y in zip(M[k],M[i])]
    return det,[row[n:] for row in M]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def matvec(A,b):
    return tuple(dot(v,b) for v in A)

def root_data(r):
    A=[[2*int(i==j) for j in range(r)] for i in range(r)]
    for i,j in [(k,k+1) for k in range(r-2)]+[(2,r-1)]:
        A[i][j]=A[j][i]=-1
    det,Inv=inverse(A)
    assert det=={6:3,7:2,8:1}[r]
    scale=lcm(*(x.denominator for row in Inv for x in row))
    H=[[int(x*scale) for x in row] for row in Inv]
    assert all(x>0 for row in H for x in row)
    R={tuple(int(i==j) for j in range(r)) for i in range(r)}
    pending=list(R)
    while pending:
        alpha=pending.pop()
        for i,a in enumerate(matvec(A,alpha)):
            beta=tuple(x-int(i==j)*a for j,x in enumerate(alpha))
            if beta not in R:
                R.add(beta)
                pending.append(beta)
    assert len(R)=={6:72,7:126,8:240}[r]
    assert all(dot(x,matvec(A,x))==2 for x in R)
    return A,scale,H,sorted(R)

def records(r):
    A,scale,H,R=root_data(r)
    ranges=[range(1+isqrt(9*scale//H[i][i])) for i in range(r)]
    for k in product(*ranges):
        z=matvec(H,k)
        norm=F(dot(k,z),scale)
        if not 0<norm<=9:continue
        slice_=[a for a in R if dot(a,k)==1]
        max_degree=max((sum(dot(a,matvec(A,b))==1 for b in slice_) for a in slice_),default=0)
        cap=len(slice_)
        if r==8 and norm==2:
            assert all(v%scale==0 for v in z)
            t=tuple(v//scale for v in z)
            root_set=set(slice_)
            for a in slice_:
                b=tuple(y-x for x,y in zip(a,t))
                assert b!=a and b in root_set and dot(a,matvec(A,b))==-1
            assert cap%2==0
            cap//=2
        yield {'type':f'E{r}','dominant_inner_products':k,
               'norm_squared':str(norm),'slice_size':len(slice_),
               'largest_slice_degree':max_degree,'component_size_bound':cap}


def tri_bounds(weight_sum):
    out=[]
    for a in range(1,21):
        b=weight_sum-a
        if a<=b<=20:
            out.append((a,b,comb(a-1,2)+comb(b-1,2)+a-1))
    return out

k0=tri_bounds(30)
k2=tri_bounds(28)
assert max(x[2] for x in k0)==216
assert [x for x in k2 if x[2]>=198]==[(8,20,199)]
assert comb(7,2)+comb(19,2)==192<198
rows=[row for rank in (6,7,8) for row in records(rank)
      if F(row['norm_squared'])<=F(20,3)]
eligible=[(x['type'],x['norm_squared'],x['largest_slice_degree'],x['component_size_bound'])
          for x in rows if x['largest_slice_degree']>=26]
assert eligible==[('E8','2',27,28)]
assert max(x['largest_slice_degree'] for x in rows)==27
assert (4*180-20*26)//2==100>3*28
print(json.dumps({'triangles_k0':k0,'triangles_k2':k2,'slices':rows,
                  'eligible_k2':eligible,'required_k2':100,'max_k2_supported':84},
                 sort_keys=True,indent=2))
