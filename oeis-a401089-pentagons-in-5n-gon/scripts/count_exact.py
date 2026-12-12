"""Exact cyclotomic counting for formula cross-check and fixed even tables."""
from functools import lru_cache
from collections import defaultdict
from itertools import product

def divide(f,g):
    f=f[:]
    out=[0]*(len(f)-len(g)+1)
    for i in reversed(range(len(out))):
        q=f[i+len(g)-1]
        out[i]=q
        if q:
            for j,c in enumerate(g):
                f[i+j]-=q*c
    assert not any(f)
    return out

@lru_cache(None)
def cyclotomic(n):
    f=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            f=divide(f,cyclotomic(d))
    return f

def enc_powers(n):
    f=cyclotomic(n)
    d=len(f)-1
    a=[1]+[0]*(d-1)
    vectors=[]
    for _ in range(n):
        vectors.append(a)
        z=a[-1]
        a=[-z*f[0]]+[a[j-1]-z*f[j] for j in range(1,d)]
    assert a==vectors[0]
    peak=max(abs(c) for a in vectors for c in a)
    shift=(20*peak+1).bit_length()
    def enc(a):
        v=0
        for x in reversed(a):
            v=(v<<shift)+x
        return v
    return [enc(a) for a in vectors]

def counts(M,gap,phase,domain,nonconstant=False):
    # Root of order 2M. The primitive phase is the weight at index 1.
    powers=enc_powers(2*M)
    vals=[{u:powers[(k*phase+u)%(2*M)]+powers[(k*phase-u)%(2*M)]
           for u in domain} for k in range(5)]
    fits={u:[v for v in domain if abs(u-v)<=gap and gap<=u+v<=2*M-gap]
          for u in domain}
    fb={u:set(a) for u,a in fits.items()}
    pairs=defaultdict(list)
    for a in domain:
        for b in fits[a]:
            pairs[vals[0][a]+vals[1][b]].append((a,b))
    z=nz=0
    for d in domain:
        for c in fits[d]:
            cd=vals[2][c]+vals[3][d]
            for e in fits[d]:
                for a,b in pairs.get(-cd-vals[4][e],()):
                    if b not in fb[c] or a not in fb[e]:
                        continue
                    if nonconstant and a==b==c==d==e:
                        continue
                    iszero=not sum(vals[0][u] for u in (a,b,c,d,e))
                    z+=iszero
                    nz+=not iszero
    return z,nz

def f(n):
    if n%2: return n*(3*n+1)//2
    if n%3: return 4*n*n
    return 4*n*n+(25 if n%12 else 45)*n

def even_tables():
    expect={1:[(0,0),(10,5),(10,10)],3:[(20,20),(30,20),(70,75)]}
    for D in (1,3):
        out=[]
        for parity in (0,1,None):
            domain=[v for v in range(1,10*D) if parity is None or v%2==parity]
            z,nz=counts(10*D,4*D,8*D,domain,True)
            assert nz%2==0
            out.append((z,nz//2))
        assert out==expect[D]
        print('fixed table',D,out,flush=True)

def full(n):
    domains=[range(2-p,5*n,2) for p in (0,1)]
    _,num=zip(*(counts(5*n,2*n,4*n,dom) for dom in domains))
    assert sum(num)%2==0
    return n*sum(num)//2

if __name__=='__main__':
    even_tables()
    for n in [*range(1,32),35,42,43,49,60,70,84,105]:
        actual=full(n)
        assert actual==f(n),(n,actual,f(n))
        print('full exact',n,actual,flush=True)
