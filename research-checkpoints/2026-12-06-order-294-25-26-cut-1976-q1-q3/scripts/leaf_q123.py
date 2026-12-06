from itertools import combinations, permutations
from bipart_mask_lp import system, shapes

def pair_vectors(degrees):
    n=len(degrees)
    pairs=list(combinations(range(n),2))
    left=list(degrees)
    v=[]
    def go(t):
        if t==len(pairs):
            if not any(left): yield tuple(v)
            return
        a,b=pairs[t]
        ma=min(left[a],left[b])
        mi=left[a] if b==n-1 else 0
        for k in range(mi,ma+1):
            v.append(k);left[a]-=k;left[b]-=k
            yield from go(t+1)
            v.pop();left[a]+=k;left[b]+=k
    yield from go(0)

def shape(ports,leaves):
    p=len(ports)+sum(leaves)
    n=p+len(leaves)
    E=[(i,p+j) for i,s in enumerate(ports) for j in s]
    i=len(ports)
    for j,a in enumerate(leaves):
        for _ in range(a): E.append((i,p+j));i+=1
    R=[[int(k in (i,j)) for k in range(n)] for i,j in E]
    for j in range(len(leaves)): assert sum(r[p+j] for r in R)==7
    return R,p

def cases():
    name,R,p=next(shapes())
    yield 1,name,R,p
    n=5
    P=list(combinations(range(n),2))
    for h,leaves in enumerate(((2,0,0,0,0),(1,1,0,0,0))):
        sym=[tuple(P.index(tuple(sorted((m[a],m[b])))) for a,b in P)
             for m in permutations(range(n)) if tuple(leaves[j] for j in m)==leaves]
        for v in pair_vectors(tuple(4+x for x in leaves)):
            if v!=min(tuple(v[j] for j in s) for s in sym): continue
            ports=[tuple(k for k in range(n) if k not in P[j]) for j,c in enumerate(v) for _ in range(c)]
            assert len(ports)==11
            R,p=shape(ports,leaves)
            yield 2,(h,v),R,p
    R,p=shape([(0,1,2)]*6,(1,1,1))
    yield 3,'7hub-three-leaf',R,p

if __name__=='__main__':
    import json
    from scipy.optimize import linprog
    import numpy as np
    for k,(q,desc,R,p) in enumerate(cases()):
        A,b,E,M,n=system(R,p,17 if q<=2 else 15,16 if q<=2 else 8)
        C=np.asarray(A,dtype=np.int64)
        w=C[:n].sum(axis=0)
        f=linprog(b,A_ub=-C.T,b_ub=[0]*M,bounds=[(-1,1)]*E+[(0,1)]*(len(b)-E))
        print(k,q,desc,M,f.success,f.fun,flush=True)
        if f.success and f.fun<-1.e-6:
            for rate in (100,1000,10000,100000,1000000):
                y=np.rint(f.x*rate).astype(np.int64);y[E:]=np.maximum(0,y[E:])
                y[:n]+=int(max(0,np.max((-y@C+w-1)//w,initial=0)))
                if np.min(y@C,initial=0)>=0 and y@b<0:
                    print(json.dumps([k,[[j,int(v)]for j,v in enumerate(y)if v]],separators=(',',':')),flush=True)
                    break
            else:raise ValueError(k)
