from fractions import Fraction as F
from itertools import product
import sys
from root_data import root_data,dot,matvec,low_dual
A,sc,H,R=root_data(7)
z=(0,0,0,0,0,1,0)
Z=matvec(H,z)
V=[a for a in R if dot(a,z)==1]
I={a:i for i,a in enumerate(V)}
P=[[I[tuple(x-(dot(A[j],a) if i==j else 0) for i,x in enumerate(a))]
    for a in V] for j in range(7) if not z[j]]
P=[[1<<i for i in p] for p in P]
def move(m,p):
    out=0
    while m:
        b=m&-m;m^=b
        out|=p[b.bit_length()-1]
    return out
M={int(l) for l in sys.stdin}
print('triangle masks:',len(M))
dual=low_dual(A,sc,H)
while M:
    m=min(M)
    Q=[m];M.remove(m)
    for a in Q:
        for p in P:
            b=move(a,p)
            if b in M:
                Q.append(b);M.remove(b)
    C=[v for i,v in enumerate(V) if m>>i&1]
    assert len(C)==20
    G=[[dot(a,matvec(A,b))==1 for b in C] for a in C]
    k=[16-sum(row) for row in G]
    target=k+[18*x-sc*sum(v[j] for v in C) for j,x in enumerate(Z)]
    cols=[];lims=[]
    for p,(c,norm) in sorted(dual.items()):
        x=[dot(v,p) for v in C]
        if not 0<sum(x)<=15 or min(x)<0 or max(x)>1: continue
        if sum(x)%2 and norm!=F(3,2): continue
        if any(a and (not d or dot(x,row)>7) for a,d,row in zip(x,k,G)):continue
        cols.append(x+list(c))
        lims.append(min(1 if sum(x)>6 else 216,int(2/(norm-1)),*(d for a,d in zip(x,k) if a)))
    by_row=list(zip(*cols))
    count=0
    for weights in product(*(range(b+1) for b in lims)):
        if all(dot(weights,row)==t for row,t in zip(by_row,target)):
            count+=1
    print(m,len(Q),len(cols),lims,count)
    assert count==0
