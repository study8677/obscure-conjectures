from rank_three_compat import *
from row_moments import admissible_high
from helpers import eval_box

def build(T,mo,ix):
    n,l,h,a,b,c,_,_,_,_=T
    ty,pp,S,E,e,L,U=mo
    P,Q,R=pp;ds=(l,h);g=gcd(n,b*c);V=b*c
    diag=tuple((n*(d*d+(1-b-c)*d+V)-V)//g for d in ds)
    x,y,z=map(diag.__getitem__,ty)
    M=((x,P,Q),(P,y,R),(Q,R,z));new=ty[ix],*M[ix]
    k=len(S);G=[];gg=[]
    E=[row+[0]*k for row in E];e=e[:]
    def sparse(arr):
        x=[0]*(2*k)
        for i,t in arr:x[i]+=t
        return x
    count=[]
    for i,s in enumerate(S):
        q=(s[ix+1]*g+V)//n
        p=d=ds[ty[ix]];f=ds[s[0]]
        edges=tuple(z for z in (0,1) if max(0,p+f-2*z-n+2)<=q-(b+c-p-f)*z<=min(p,f)-z)
        same=int(s==new)
        G.append(sparse([(i,-1),(k+i,1)]));gg.append(-same)
        if 0 not in edges:G.append(sparse([(i,1),(k+i,-1)]));gg.append(same)
        mx=U[i]-same if 1 in edges else 0
        count.append(mx)
    E.append([0]*k+[1]*k);e.append(ds[ty[ix]])
    for j,p in enumerate(M[ix],1):
        E.append([0]*k+[s[j] for s in S]);e.append((ds[ty[ix]]-a)*p)
    poss=list(admissible_high(T,ty[ix]))
    G.append([0]*k+[s[0] for s in S]);gg.append(max(poss))
    G.append([0]*k+[-s[0] for s in S]);gg.append(-min(poss))
    for XX,xx in ((E,e),(G,gg)):
        for j,row in enumerate(XX):
            d=reduce(gcd,row,abs(xx[j]))
            if d>1:XX[j]=[s//d for s in row];xx[j]//=d
    return E,e,G,gg,L+[0]*k,U+count
