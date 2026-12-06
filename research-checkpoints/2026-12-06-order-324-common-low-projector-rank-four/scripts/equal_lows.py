from rank_three import *
from itertools import combinations_with_replacement
alpha=(-14,-5,4,13)
diag=(16,35,36,19)
D=1512;N=152
def pairs(i,j):
    A,B=diag[i],diag[j]
    out=set()
    for x in range(-isqrt(A*B),isqrt(A*B)+1):
        p=9*x+alpha[i]*alpha[j]
        if p%4:continue
        p//=4
        if (p+23)%9:continue
        cd=(p+23)//9
        if any(0<=cd+9*z<=34-z for z in (0,1)):out.add(x)
    return out
def model():
    Q=[[pairs(i,j) for j in range(4)] for i in range(4)]
    C=comb(N,3)
    for ty in combinations_with_replacement(range(4),3):
        a,b,c=map(diag.__getitem__,ty)
        perm=[p for p in permutations(range(3)) if tuple(ty[i] for i in p)==ty]
        for p,q,v in product(*(sorted(Q[i][j]) for i,j in ((ty[0],ty[1]),(ty[0],ty[2]),(ty[1],ty[2])))):
            if a*b<=p*p:continue
            de=a*b*c+2*p*q*v-a*v*v-b*q*q-c*p*p
            if de<=0 or de*C<D**3:continue
            qq=de
            while (x:=gcd(qq,D))>1:qq//=x
            if isqrt(qq)**2!=qq:continue
            M=((a,p,q),(p,b,v),(q,v,c))
            if any((M[k[0]][k[1]],M[k[0]][k[2]],M[k[1]][k[2]])<(p,q,v) for k in perm):continue
            C3=adj(M);aa=C3[2][2]
            anchors=[(i,*row) for i,row in zip(ty,M)]
            S=[]
            for j,dd in enumerate(diag):
                for x,y in product(sorted(Q[ty[0]][j]),sorted(Q[ty[1]][j])):
                    bb=C3[0][2]*x+C3[1][2]*y
                    cc=C3[0][0]*x*x+2*C3[0][1]*x*y+C3[1][1]*y*y-de*dd
                    disc=bb*bb-aa*cc
                    if disc<0:continue
                    vv=isqrt(disc)
                    if vv*vv!=disc:continue
                    for z0 in {-bb+vv,-bb-vv}:
                        if z0%aa:continue
                        z=z0//aa
                        if z not in Q[ty[2]][j]:continue
                        if any(abs(dot(row,(x,y,z)))>de for row in C3):continue
                        S.append((j,x,y,z))
            S=sorted(set(S+anchors));L=[int(s in anchors) for s in S]
            U=[(44,107,52,17)[s[0]] if diag[s[0]] in Q[s[0]][s[0]] else 1 for s in S]
            E=[[1 for s in S],[alpha[s[0]] for s in S],[alpha[s[0]]**2 for s in S]]
            e=[N,-688,10856]
            for j in range(1,4):
                E.append([s[j] for s in S]);e.append(0)
                E.append([s[j]*alpha[s[0]] for s in S]);e.append(0)
            for j in range(3):
                for k in range(j,3):
                    E.append([s[j+1]*s[k+1] for s in S]);e.append(D*M[j][k])
            for j,row in enumerate(E):
                dd=reduce(gcd,row,abs(e[j]))
                if dd>1:E[j]=[x//dd for x in row];e[j]//=dd
            yield ty,(p,q,v),S,E,e,L,U
