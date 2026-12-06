from itertools import product
from math import gcd
from functools import reduce
from collections import Counter
def unpack(line):
    a=list(map(int,line.split()))
    M=tuple(tuple(a[4*j:4*j+4]) for j in range(4))
    det,k,m,n=a[16:20];z=a[20:];assert len(z)==4*(m+n)
    S=[(int(i>=m),*z[4*i:4*i+4]) for i in range(m+n)]
    T=list(enumerate(M));anchors=[(int(i>=k),*r) for i,r in T]
    return M,det,k,sorted(set(S+anchors)),anchors
def bits(ds,i,j,p):
    d,e=ds[i],ds[j]
    ss,off=(63,3) if ds==(31,33) else (81,5)
    return tuple(z for z in (0,1) if max(0,d+e-2*z-322)<=p+off+(d+e-ss)*z<=min(d,e)-z)
def problem(tag,line):
    M,det,k,S,anchors=unpack(line)
    ds=(31,33) if tag=='31-33' else (41,42)
    ns=(122,202) if tag=='31-33' else (204,120)
    # Every non-anchor type must be compatible with all compulsory anchors.
    S=[s for s in S if s in anchors or all(bits(ds,v[0],s[0],s[i+1]) for i,v in enumerate(anchors))]
    L=[int(s in anchors) for s in S]
    norms=(8,12) if tag=='31-33' else (16,19); D=850 if tag=='31-33' else 1386
    U=[min(ns[s[0]],D//norms[s[0]]) if bits(ds,s[0],s[0],norms[s[0]]) else 1 for s in S]
    E=[[int(s[0]==i) for s in S] for i in (0,1)];e=list(ns)
    for j in range(1,5):E.append([s[j] for s in S]);e.append(0)
    for i in range(4):
        for j in range(i,4):
            E.append([s[i+1]*s[j+1] for s in S]);e.append(D*M[i][j])
    def reduce_rows(E,e):
        for j,row in enumerate(E):
            d=reduce(gcd,row,abs(e[j]))
            if d>1:E[j]=[v//d for v in row];e[j]//=d
    reduce_rows(E,e)
    return (M,k),S,anchors,ds,(E,e,[],[],L,U)
def neighbor(S,anchors,ds,problem,j):
    E,e,_,_,L,U=problem
    r=len(S)
    G=[];g=[];E=[x+[0]*r for x in E];e=e[:]
    d=ds[anchors[j][0]]
    EE=[[] for _ in range(5)];ee=[d]+[(d-(2 if ds==(31,33) else 3))*p for p in anchors[j][1:]]
    vv=[]
    for i,s in enumerate(S):
        zz=bits(ds,anchors[j][0],s[0],s[j+1]);self_=int(s==anchors[j])
        vv.append(U[i]-self_ if 1 in zz else 0)
        row=[0]*(2*r);row[i]=-1;row[r+i]=1
        G.append(row);g.append(-self_)
        if 0 not in zz:G.append([-v for v in row]);g.append(self_)
        EE[0].append(1)
        for k in range(1,5):EE[k].append(s[k])
    E+=[[0]*r+r0 for r0 in EE];e+=ee
    return E,e,G,g,L+[0]*r,U+vv

