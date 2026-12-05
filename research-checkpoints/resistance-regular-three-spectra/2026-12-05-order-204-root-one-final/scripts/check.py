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
    ranges=[range(1+isqrt(12*scale//H[i][i])) for i in range(r)]
    for k in product(*ranges):
        z=matvec(H,k)
        norm=F(dot(k,z),scale)
        if not 0<norm<=12:continue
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



eligible=[]
for r in (6,7,8):
 for x in records(r):
    m=13*F(x['norm_squared'])
    if m.denominator==1 and m<=x['component_size_bound'] and x['largest_slice_degree']>=11:
       eligible.append([x['type'],int(m),x['norm_squared'],x['component_size_bound']])
assert eligible==[['E7',26,'2',32],['E8',26,'2',28],['E8',52,'4',64]]
assert 2*52==8*13
m=26
trace=2*m-13; squares=(4+11)*m-13*13
assert trace==39 and squares==221
assert trace**2>6*squares
shifted=trace-7*5; ss=squares-2*5*trace+7*25
assert shifted==4 and ss==6 and shifted**2>2*ss
bounds=[]
for n_e8 in range(156//26+1):
   m_line=156-26*n_e8
   count=4*n_e8+F(m_line,12)
   assert count>=13>10
   bounds.append([n_e8,m_line,str(count)])
print(json.dumps({'eligible_exceptional_component_types':eligible,
                  'E7_trace_square_test': [trace**2,6*squares],
                  'E8_shifted_moments':[shifted,ss],
                  'global_above_five_lower_bounds':bounds,
                  'global_interlacing_upper_bound':10},sort_keys=True,indent=2))
