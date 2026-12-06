from model import *
from row_moments import admissible_high
from itertools import combinations
def two_frame(tag,line,sel,z):
    key,S,anchors,ds,P=problem(tag,line)
    E,e,_,_,lo,up=P
    m=len(S);num=m*4
    def sparse(values):
        out=[0]*num
        for k,v in values:out[k]+=v
        return out
    (M,cut)=key;v,w=sel
    AA=[anchors[i] for i in sel];I,J=AA[0][0],AA[1][0]
    p=M[v][w]
    if z not in bits(ds,I,J,p):return
    E=[row+[0]*(3*m) for row in E];e=e[:]
    G=[];g=[]
    extra=[S.index(A) for A in AA]
    for j,s in enumerate(S):
        i=s[0];rem=int(j in extra)
        for k,(I_,*v) in enumerate(AA):
            dot=s[sel[k]+1]
            yy=(1+k)*m+j
            allowed=bits(ds,I_,i,dot)
            G.append(sparse([(yy,1),(j,-1)]));g.append(-rem)
            if 0 not in allowed:G.append(sparse([(yy,-1),(j,1)]));g.append(rem)
            if 1 not in allowed:E.append(sparse([(yy,1)]));e.append(0)
        z0=m*3+j;v0=m+j;u0=2*m+j
        G.append(sparse([(z0,1),(v0,-1)]));g.append(0)
        G.append(sparse([(z0,1),(u0,-1)]));g.append(0)
        G.append(sparse([(z0,-1),(v0,1),(u0,1),(j,-1)]));g.append(-rem)
    T={'40-42':(324,40,42,2,36,45,4,101,218,247), '49-52':(324,49,52,6,42,54,4,50,269,258),'39-43':(324,39,43,2,36,45,4,155,164,83),'40-43':(324,40,43,3,36,45,4,131,188,76),'46-47':(324,46,47,9,36,49,4,51,268,100)}[tag]
    for k,(i,*x) in enumerate(AA):
        d=ds[i];_,*y=AA[1-k]
        e0=[d-z]+[(d-params(ds)[0])*u-z*v for u,v in zip(x,y)]
        for j,bound in enumerate(e0):
            E.append(sparse([((1+k)*m+i1,1 if j==0 else x1[j]) for i1,x1 in enumerate(S)]));e.append(bound)
        poss=list(admissible_high(T,i))
        for direction,bound in ((1,max(poss)-z*AA[1-k][0]),(-1,-min(poss)+z*AA[1-k][0])):
            G.append(sparse([((1+k)*m+j,direction*s[0]) for j,s in enumerate(S)]));g.append(bound)
    E.append(sparse([(3*m+j,1) for j in range(m)]));e.append((p*gcd(324,params(ds)[1]*params(ds)[2])+params(ds)[1]*params(ds)[2])//324+(ds[I]+ds[J]-params(ds)[1]-params(ds)[2])*z)
    for X,x in ((E,e),(G,g)):
        for i,row in enumerate(X):
            d=reduce(gcd,row,abs(x[i]))
            if d>1:X[i]=[v//d for v in row];x[i]//=d
    C=[up[j]-int(j in extra) for j in range(m)]
    return E,e,G,g,lo+[0]*(3*m),up+C*3
