from math import comb
from itertools import product
from fractions import Fraction as F
B=[[24,12,16,8,18,12,6],[12,7,8,4,9,6,3],
    [16,8,12,6,12,8,4],[8,4,6,4,6,4,2],[18,9,12,6,15,10,5],
    [12,6,8,4,10,8,4],[6,3,4,2,5,4,3]]
E={(0,1),(0,2),(2,3),(0,4),(4,5),(5,6)}
A=[[2 if i==j else -int(tuple(sorted((i,j))) in E)for j in range(7)]for i in range(7)]
assert all(sum(A[i][k]*B[k][j]for k in range(7))==2*(i==j)for i,j in product(range(7),repeat=2))
dots=lambda X,y:tuple(sum(a*b for a,b in zip(row,y))for row in X)
scalar=lambda x,y:sum(a*b for a,b in zip(x,y))
roots={tuple(int(i==j)for i in range(7))for j in range(7)}
while True:
 extra={tuple(a-d*(i==j)for i,a in enumerate(x))for x in roots for j,d in enumerate(dots(A,x))}
 if extra<=roots:break
 roots|=extra
assert len(roots)==126

def invert(B):
    M=[[F(x) for x in row]+[F(i==j) for j in range(len(B))] for i,row in enumerate(B)]
    for i in range(len(B)):
        t=next((k for k in range(i,len(B)) if M[k][i]),None)
        if t is None:return None
        M[t],M[i]=M[i],M[t]
        d=M[i][i]
        M[i]=[x/d for x in M[i]]
        for j in range(len(B)):
            if j!=i:
                a=M[j][i]
                M[j]=[x-a*y for x,y in zip(M[j],M[i])]
    return tuple(tuple(M[i][len(B):]) for i in range(len(B)))

# Evaluations of a norm-two dual vector against the simple roots
# are integral and each in [-2,2]. Every such vector is a root.
W={w for w in product(range(-2,3),repeat=7) if scalar(w,dots(B,w))==4}
assert W=={dots(A,r) for r in roots}
p=min(roots)
w=dots(A,p)
orb={p}
while True:
    extra={tuple(a-d*(i==j) for i,a in enumerate(x))
           for x in orb for j,d in enumerate(dots(A,x))}
    if extra<=orb:
        break
    orb|=extra
assert orb==roots

S=sorted(r for r in roots if scalar(r,w)==1)
assert len(S)==32
G=[[scalar(r,dots(A,s)) for s in S] for r in S]
assert all(row.count(-1)==1 and row.count(1)==15 and row.count(0)==15 for row in G)
pairs=[(i,row.index(-1)) for i,row in enumerate(G) if i<row.index(-1)]
assert len(pairs)==16 and len(set(sum((list(x) for x in pairs),[])))==32
adj=[sum(1<<j for j,g in enumerate(row) if g==1) for row in G]


from collections import Counter
from math import lcm
from pathlib import Path
import subprocess,tempfile
from functools import lru_cache
@lru_cache(None)
def inverse(J):
    return invert([[G[i][j] for j in J] for i in J])

@lru_cache(None)
def bit_patterns(basis):
    inv=inverse(basis)
    den=lcm(*(v.denominator for row in inv for v in row))
    U=[[int(v*den) for v in row] for row in inv]
    E=[[sum(G[i][basis[j]]*U[j][k] for j in range(7))
        for k in range(7)] for i in range(32)]
    prep=[]
    for b in product((0,1),repeat=7):
        q=scalar(b,dots(U,b))
        s=sum(dots(U,b))
        if q>3*den or s<=0:
            continue
        z=dots(E,b)
        bad=sum(1<<i for i,x in enumerate(z) if x not in (0,den))
        prep.append((bad,F(q,s)))
    return prep

def census():
    source=Path(__file__).resolve().with_name('census.cpp')
    data='\n'.join(f'{a} {b}' for a,b in pairs)+'\n'+' '.join(map(str,adj))+'\n'
    with tempfile.TemporaryDirectory() as directory:
        exe=Path(directory)/'census'
        subprocess.run(['g++','-std=c++20','-O3',str(source),'-o',str(exe)],check=True)
        out=subprocess.run([str(exe)],text=True,input=data,capture_output=True,check=True).stdout
    C=Counter()
    T=Counter()
    R={}
    summary={}
    seen=set()
    for line in out.splitlines():
        vals=line.split()
        if vals[0]!='mask':
            m,k=map(int,vals)
            summary[m]=k
            continue
        m,mask=map(int,vals[1:])
        assert mask not in seen
        seen.add(mask)
        J=tuple(i for i in range(32) if mask>>i&1)
        assert len(J)==m and all((mask&adj[i]).bit_count()>=6 and (mask&adj[i]).bit_count()%2==0 for i in J)
        assert all(not(mask>>i&1 and mask>>j&1) for i,j in pairs)
        C[m]+=1
        B=()
        for i in J:
            W=B+(i,)
            if inverse(W) is not None:
                B=W
                if len(B)==7:
                    break
        T[m,len(B)]+=1
        if len(B)==7:
            ratio=min(qs for bad,qs in bit_patterns(B) if not bad&mask)
            R[m]=min(R.get(m,ratio),ratio)
    assert all(summary[m]==C[m] for m in range(7,17))
    assert summary=={7:0,8:60,9:0,10:192,11:0,12:3280,13:0,14:0,15:32,16:5376}
    assert T=={(8,5):60,(10,5):192,(12,6):1840,(12,7):1440,
               (15,6):32,(16,6):12,(16,7):5364}
    assert R=={12:F(1),16:F(1)}
    for m,t in [(12,F(99,125)),(16,F(119,125))]:
        assert (2*m+(78-m)-63-F(36,5))/25==t
    print('candidate census',summary)
    print('rank counts',sorted(T.items()))
    print('minimum q/s',R)
    return summary,T,R

if __name__=='__main__':
    census()
