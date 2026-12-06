from math import gcd,isqrt,comb
from itertools import permutations,product
from functools import reduce
from collections import Counter
def pair(n,b,c,di,dj,A,B,g):
    t=b*c; cap=isqrt(A*B); step=n//g;offset=t//g
    return tuple(p for p in range(-cap+(cap-offset)%step,cap+1,step)
        if any(max(0,di+dj-2*z-n+2)<= (p*g+t)//n-(b+c-di-dj)*z <=min(di,dj)-z for z in (0,1)))
def adj(A):
    a,b,c=A[0][0],A[1][1],A[2][2];p,q,r=A[0][1],A[0][2],A[1][2]
    return ((b*c-r*r,q*r-p*c,p*r-q*b),(q*r-p*c,a*c-q*q,p*q-a*r),(p*r-q*b,p*q-a*r,a*b-p*p))
def model(t):
    n,l,h,a,b,c,r,s,u,H=t
    assert r==3
    g=gcd(n,b*c);diag=tuple((n*(d*d+(1-b-c)*d+b*c)-b*c)//g for d in (l,h))
    D=n*(a-b)*(a-c)//g;nb=n-H,H
    if min(diag)<0:return
    Q=[[pair(n,b,c,d,e,diag[i],diag[j],g) for j,e in enumerate((l,h))] for i,d in enumerate((l,h))]
    limits=[[set(vs) for vs in line] for line in Q]
    C=comb(n,3)
    for k in range(4):
        if k>nb[0] or 3-k>nb[1]:continue
        ty=(0,)*k+(1,)*(3-k)
        a,b,c=map(diag.__getitem__,ty)
        if min(a,b,c)<=0:continue
        perm=[p for p in permutations(range(3)) if tuple(ty[i] for i in p)==ty]
        for p,q,v in product(Q[ty[0]][ty[1]],Q[ty[0]][ty[2]],Q[ty[1]][ty[2]]):
            if a*b<=p*p:continue
            de=a*b*c+2*p*q*v-a*v*v-b*q*q-c*p*p
            if de<=0 or de*C<D**3:continue
            qq=de
            while (x:=gcd(qq,D))>1:qq//=x
            if isqrt(qq)**2!=qq:continue
            M=((a,p,q),(p,b,v),(q,v,c))
            if any((M[k[0]][k[1]],M[k[0]][k[2]],M[k[1]][k[2]])<(p,q,v) for k in perm):continue
            C3=adj(M);aa=C3[2][2]
            S=[]
            anchors=[(i,*row) for i,row in zip(ty,M)]
            for j,dd in enumerate(diag):
                for x,y in product(Q[ty[0]][j],Q[ty[1]][j]):
                    bb=C3[0][2]*x+C3[1][2]*y
                    cc=C3[0][0]*x*x+2*C3[0][1]*x*y+C3[1][1]*y*y-de*dd
                    disc=bb*bb-aa*cc
                    if disc<0:continue
                    vv=isqrt(disc)
                    if vv*vv!=disc:continue
                    for z0 in {-bb+vv,-bb-vv}:
                        if z0%aa:continue
                        z=z0//aa
                        if z not in limits[ty[2]][j]:continue
                        if any(abs(dot(row,(x,y,z)))>de for row in C3):continue
                        S.append((j,x,y,z))
            S=sorted(set(S+anchors));L=[int(s in anchors) for s in S]
            U=[nb[s[0]] if diag[s[0]] in limits[s[0]][s[0]] else 1 for s in S]
            E=[[int(s[0]==j) for s in S] for j in (0,1)];e=list(nb)
            for j in range(1,4):E.append([s[j] for s in S]);e.append(0)
            for j in range(3):
                for k in range(j,3):
                    E.append([s[j+1]*s[k+1] for s in S]);e.append(D*M[j][k])
            for j,row in enumerate(E):
                dd=reduce(gcd,row,abs(e[j]))
                if dd>1:E[j]=[x//dd for x in row];e[j]//=dd
            yield ty,(p,q,v),S,E,e,L,U
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def optimum(u,E,e,L,U):
    k=len(L)
    return sum(q*(l if q>=0 else h) for q,l,h in zip([sum(v*y[i] for v,y in zip(u,E)) for i in range(k)],L,U))-dot(u,e)
