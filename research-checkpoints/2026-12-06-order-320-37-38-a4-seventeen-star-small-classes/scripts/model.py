from roster import *
from math import comb,lcm,isqrt

def ldl(G):
    n=len(G)
    L=[[F(0)]*n for _ in range(n)];D=[]
    for i in range(n):
        d=G[i][i]-sum(D[k]*L[i][k]**2 for k in range(i))
        if d<0:return
        L[i][i]=1;D.append(d)
        for j in range(i+1,n):
            t=G[j][i]-sum(D[k]*L[j][k]*L[i][k] for k in range(i))
            if not d:
                if t:return
            else:L[j][i]=t/d
    return L,D

def integral(LD, inp, extras):
    L,D=LD;g=len(D);T=[];q=[]; scales=[]
    for i in range(g):
        x=[-sum(L[i][k]*T[k][j] for k in range(j,i)) for j in range(i)]+[F(1)]
        T.append(x)
        v=[xj*inp[j] for j,xj in enumerate(x)]
        u=lcm(*(z.denominator for z in v)); row=[int(z*u) for z in v]
        q.append(row)
        scales.append((F(1,u*u)/D[i]) if D[i] else F(0))
    M=lcm(*(z.denominator for z in scales+extras))
    return q,[int(z*M) for z in scales],M

def node(S,E):
    w=sum(S); k=39-w; b=88-3*k-w
    g=len(S); A=matrix(S,E); m=19; c=F(1,8); R=F(18,28); J=3-c-R
    U=ldl([[F(v,28) for v in row] for row in A])
    B=[[(F(1,S[i]) if i==j else 0)+1-c-F(A[i][j],28) for j in range(g)] for i in range(g)]
    V=ldl(B)
    if V is None:return
    slack=[s+b for s in S]
    for i,j,w in E:slack[i]-=S[j]*w;slack[j]-=S[i]*w
    opts=[]
    rm,rv,rd=integral(U,[F(1,28)]*g,[R])
    bdens=[lcm(s,28,c.denominator) for s in S]
    bm,bv,bd=integral(V,[F(1,d) for d in bdens],[J]+[F(1,s) for s in S])
    diffs=[[isqrt(18*(44-2*A[i][j])) for j in range(g)] for i in range(g)]
    lower=[min(m-slack[j]-diffs[i][j] for j in range(g)) for i in range(g)]
    for i,s in enumerate(S):
        q=[]
        for r in range(s+1):
            t=r-F(r*r,s)
            if t>J:continue
            for a in range(max(-4,lower[i],m-slack[i] if r else -m),m+1):
                z=F(a,28);y=F(r,s)-z-c
                if z*z>R*F(22,28) or y*y>(J-t)*B[i][i]:continue
                q.append((r,a,int(t*bd),int(y*bdens[i]),comb(s,r)))
        opts.append(q)
    cols=[]
    rb=int(R*rd);bb=int(J*bd)
    def walk(xs,ans,bins,rs,bs,caps,hits,canhit):
        i=len(xs)
        if i==g:
            if not hits:return
            nr=sum(x[0] for x in xs)
            if any((x[0]<s and a<nr-4) or (x[0]>0 and a>nr+k-9) for x,s,a in zip(xs,S,ans)):return
            q=F(rs,rd)+F(bs,bd)+c
            cols.append(([x[0] for x in xs],ans,caps*(min(248,int(2/(q-1))) if q>1 else 248)))
            return
        uz=sum(a*x for a,x in zip(rm[i],ans));vz=sum(a*x for a,x in zip(bm[i],bins))
        lo=max((a-diffs[i][j] for j,a in enumerate(ans)),default=-m)
        hi=min((a+diffs[i][j] for j,a in enumerate(ans)),default=m)
        for x in opts[i]:
            r,a,t,y,cap=x
            if a<lo or a>hi or bs+t>bb:continue
            u=uz+rm[i][i]*a;v=vz+bm[i][i]*y
            if (not rv[i] and u) or (not bv[i] and v):continue
            rr=rs+u*u*rv[i]; b2=bs+t+v*v*bv[i]
            if rr>rb or b2>bb:continue
            nxt=canhit
            if not hits and not r:
                nxt&=~((1<<(i+1))-1)
                for j in range(i+1,g):
                    if a+diffs[i][j]<m-slack[j]: nxt&=~(1<<j)
                if not nxt:continue
            walk(xs+[x],ans+[a],bins+[y],rr,b2,caps*cap,hits or bool(r),nxt)
    walk([],[],[],0,0,1,False,(1<<g)-1)
    H=[[p[0][i] for p in cols] for i in range(g)]; h=[s*k for s in S]; 
    for i,s in enumerate(S):
        H.append([p[0][i]*(p[0][i]-1) for p in cols]);h.append(s*(s-1)*(32-w))
        for j,t in enumerate(S[:i]):
            H.append([p[0][i]*p[0][j] for p in cols]);h.append(s*t*(A[i][j]+10-w))
    for i,s in enumerate(S):
        for j in range(g):
            H.append([p[0][i]*p[1][j] for p in cols])
            h.append(s*(35*A[i][j]-sum(t*A[z][j] for z,t in enumerate(S))))
    G=[[p[0][i]*(m-p[1][i]) for p in cols] for i in range(g)]+[[1]*len(cols)]
    return cols,H,h,G,[s*x for s,x in zip(S,slack)]+[248]
