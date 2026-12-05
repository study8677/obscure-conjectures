from fractions import Fraction as F

def ip(a,b): return sum(x*y for x,y in zip(a,b))
def inverse(G):
    from fractions import Fraction as F
    M=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(G)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i])
        M[i],M[j]=M[j],M[i]
        k=M[i][i];M[i]=[x/k for x in M[i]]
        for j in range(n):
            if j!=i:
                k=M[j][i];M[j]=[x-k*y for x,y in zip(M[j],M[i])]
    return [row[n:] for row in M]

fixtures=[]
for n,arms in ((6,(2,2,1)),(7,(2,3,1))):
    G=[[int(i==j)*2 for j in range(n)] for i in range(n)]
    end=1
    for arm in arms:
        k=0
        for i in range(arm):
            G[k][end]=G[end][k]=-1;k=end;end+=1
    A=inverse(G)
    assert all(z>0 for row in A for z in row)
    R={tuple(int(i==j) for j in range(n)) for i in range(n)}
    P=list(R)
    for v in P:
        for i in range(n):
            t=list(v);t[i]-=ip(G[i],v);t=tuple(t)
            if t not in R:R.add(t);P.append(t)
    assert len(R)=={6:72,7:126}[n]
    def go(Q,norm):
        i=len(Q)
        if i==n:
            if not norm:return
            S=sorted(r for r in P if ip(Q,r)==1)
            U=[[ip(r,[ip(t,s) for t in G]) for s in S] for r in S]
            if not U or max(row.count(1) for row in U)<12:return
            fixtures.append((n,Q,norm,U))
            return
        for x in range(4):
            z=norm+x*x*A[i][i]+2*x*ip(Q,A[i][:i])
            if z>6+F((26*n)//4,24):break
            go(Q+[x],z)
    go([],0)
assert [(n,str(v),len(U)) for n,Q,v,U in fixtures]==[(7,'7/2',35),(7,'3/2',27),(7,'2',32)]
assert set(row.count(1) for row in fixtures[1][3])=={16}
for i,(n,Q,v,U) in enumerate(fixtures,1):
    print(i,len(U))
    for row in U:print(*row)
