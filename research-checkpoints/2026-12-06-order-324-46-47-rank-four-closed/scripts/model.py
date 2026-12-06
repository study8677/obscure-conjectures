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
def params(ds):
    return {(40,42):(2,36,45,77,247),(49,52):(6,42,54,66,258),(39,43):(2,36,45,241,83),(40,43):(3,36,45,248,76),(46,47):(9,36,49,224,100)}[ds]

def bits(ds,i,j,p):
    d,e=ds[i],ds[j]
    a,b,c,_,_=params(ds)
    V=b*c;g=gcd(324,V)
    if (p*g+V)%324:return ()
    def X(d):return 324*(b-a)*(c-d)-(324*(d*d+(1-b-c)*d+V)-V)-c*(b-a)
    def Y(d):return 324*(d*d+(1-a-b)*d+a*b)-a*b
    out=[]
    for z in (0,1):
        k=(p*g+V)//324+(d+e-b-c)*z
        if not max(0,d+e-2*z-322)<=k<=min(d,e)-z:continue
        w=324*(b-a)*z-p*g-c*(b-a)
        t=324*(k+(a+b-d-e)*z)-a*b
        if w*w<=X(d)*X(e) and t*t<=Y(d)*Y(e):out.append(z)
    return tuple(out)
def problem(tag,line):
    M,det,k,S,anchors=unpack(line)
    ds=tuple(map(int,tag.split('-')))
    a,b,c,*ns=params(ds)
    # Every non-anchor type must be compatible with all compulsory anchors.
    S=[s for s in S if s in anchors or all(bits(ds,v[0],s[0],s[i+1]) for i,v in enumerate(anchors))]
    L=[int(s in anchors) for s in S]
    g=gcd(324,b*c)
    norms=tuple((324*(d*d+(1-b-c)*d+b*c)-b*c)//g for d in ds)
    D=324*(a-b)*(a-c)//g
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
    EE=[[] for _ in range(5)];ee=[d]+[(d-params(ds)[0])*p for p in anchors[j][1:]]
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

