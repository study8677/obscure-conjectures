def propagate(lo,up,bad,yes,forced,K,weights):
    u=up[:]
    while True:
        changed=False
        for i in range(len(u)):
            if not u[i]:continue
            if (any(lo[j] and (min(i,j),max(i,j)) in bad for j in range(len(u)) if j!=i)
                or sum(u[j] for j in yes[i])<36-K[i]+int(i in yes[i])
                or sum(lo[j] for j in forced[i] if j!=i)>36-K[i]
                or any(sum(z[j]*(u[j] if z[j]>=0 else lo[j]) for j in range(len(u)))<m for z,m in weights[i])):
                u[i]=0;changed=True
        if any(a>b for a,b in zip(lo,u,strict=True)) or not changed:return u
