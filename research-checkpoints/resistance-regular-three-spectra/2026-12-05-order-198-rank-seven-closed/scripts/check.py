"""Exact finite root-slice and arithmetic checks for the rank-seven exclusion."""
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

rows=[row for rank in (6,7,8) for row in records(rank)]
assert len(rows)==31
eligible=[(row['type'],row['norm_squared'],row['slice_size'],row['component_size_bound'])
          for row in rows if row['largest_slice_degree']>=19]
assert eligible==[('E8','2',56,28),('E8','4',64,64)]
# Arithmetic in the generalized-line and component-count steps.
poss=[]
for w in range(1,11):
    high=21-w
    baseline=(w-1)*(w-2)//2+(high-1)*(high-2)//2
    if baseline>=107 and baseline-9<=117:
        poss.append((w,high,baseline))
assert poss==[(4,17,123),(5,16,111)]
assert all(F(m*(17-m),17)>3 for m in range(4,10))
assert F(54,21)>F(5,2) and F(72,22)>3
assert min(ceil(F(44-19,2)),44-28,ceil(F(88-64,2)))==12
assert (3*180-18*18)//2==108>64
print(json.dumps({
    'dominant_root_slices':rows,
    'eligible_exceptional_slices':eligible,
    'required_degree19_high_vertices':108,
    'max_supported_in_eligible_components':64,
    'generalized_line_weight_cases':poss
},sort_keys=True,indent=2))
