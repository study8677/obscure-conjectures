from fractions import Fraction as F
from itertools import combinations_with_replacement,product,combinations
from math import comb
def rosters():
    return [ds for ds in combinations_with_replacement(range(16,29,2),3) if sum(ds)==60]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def node(ds):
    choices=list(combinations(range(3),2))
    group=[(ds[i]+ds[j]-ds[3-i-j])//2 for i,j in choices]
    assert sum(group)==30 and min(group)>=2
    types=[(h,i) for h,g in enumerate(choices) for i in g]
    C=F(20,3); CU=F(30,11);N=33
    modes=[]
    for x in product((0,1),repeat=3):
        if min(x):continue
        opt=[(0,) if x[i]!=x[j] else ((0,1) if x[i]==0 else (-1,0)) for i,j in choices]
        for sel in product(*(range(g+1) if len(v)==2 else range(1) for g,v in zip(group,opt))):
            xsum=sum(x); aa=sum((v[-1]-v[0])*z+v[0]*g for v,g,z in zip(opt,group,sel))
            v2=sum((v[-1]**2-v[0]**2)*z+v[0]**2*g for v,g,z in zip(opt,group,sel))
            norm=xsum+v2-F((xsum-aa)**2,N)
            ip=F(30*xsum+3*aa,N)
            cen=norm+(1-ip)**2/(C-CU)
            if cen>3:continue
            K=[];P=[];Z=[]
            branch=[sum((x[i]+opt[h][0])*group[h]+(opt[h][-1]-opt[h][0])*sel[h]
                        for h,g in enumerate(choices) if i in g) for i in range(3)]
            # hits, all one-low triangles through each mark, and same-large-star hits
            for h,i in types:
                j=sum(choices[h])-i
                K.append(0);P.append(0);Z.append(0)
                for q,d in [(opt[h][0],group[h]-sel[h]),(opt[h][-1],sel[h])]:
                    if d and x[i]+q:
                        K[-1]+=d
                        Z[-1]+=d*(branch[i]-1)
                        P[-1]+=d*(branch[i]-1+x[j]+q)
            if sum(K)==0:continue
            cap=(260 if cen<=1 else min(260,int(2/(cen-1))))
            if sum(K)>32:cap=min(cap,1)
            for g,t in zip(group,sel):cap*=comb(g,t)
            modes.append((x,sel,aa,ip,cen,K,P,Z,cap))
    G=[]; g=[]; labels=[]
    E=[[p[5][j] for p in modes] for j in range(6)]
    e=[group[h]*(46-ds[i]) for h,i in types]
    def add(f,v,label):
        G.append([f(z) for z in modes]);g.append(v);labels.append(label)
    for h,g0 in enumerate(group):
        add(lambda p:-F(p[1][h]*(g0-p[1][h]),g0*(g0-1)),-6,'pair contrast '+str(h))
    for f,gg0 in combinations(range(3),2):
        def md(z):
            x,sel=z[:2]
            def m(j):
                i,k=choices[j]
                opt=(0,) if x[i]!=x[k] else ((0,1) if x[i]==0 else (-1,0))
                z0,z1=opt[0],opt[-1];l=group[j]
                return (F(z0*l+(z1-z0)*sel[j],l),F(z0*z0*l+(z1*z1-z0*z0)*sel[j],l))
            a,b=m(f);c,d=m(gg0)
            return b+d-2*a*c
        add(lambda z:-md(z),-12,'cross small contrast '+str((f,gg0)))
    for i,j in choices:
        if ds[i]+ds[j]-4>32:
            add(lambda z:int(z[0][i] and z[0][j]),1,'double support cap '+str((i,j)))
    for h0,i in types:
        idx=types.index((h0,i));B=ds[i];k=46-B;t=(1636-k)//2-(B-1)*(B-2)//2
        # (A,B)=(2,B), high pairing shifts by -10, P diagonal 28.
        X=max((B-1)*(40-B)+38-(112-3*k),t-k*(k-1)//2,2*t-34*k)
        add(lambda p:-p[6][idx],-X*group[h0],'triangle '+str((h0,i)))
    return modes,E,e,G,g,labels
