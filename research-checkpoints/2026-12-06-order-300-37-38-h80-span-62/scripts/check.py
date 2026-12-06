from fast import verify
from contextlib import redirect_stdout
from functools import cache
from math import lcm,gcd,isqrt
from itertools import combinations
from collections import defaultdict,Counter
from fractions import Fraction as F
import io,sys
from pathlib import Path
import gzip,json
from itertools import product,combinations
def rank(C):
    typ,D,t,z=C
    return D[0]//2+1 if typ=='A' else len(D)+t-1
def center(C):
    typ,D,t,z=C
    return F(1) if typ=='A' else F(len(D)*t,len(D)+t)
@cache
def loc(C):
    typ,D,t,z=C
    if typ=='A':return ((F(0),F(0),0,0),(F(1),F(1),1,D[0]),(F(D[0]//2+1,4),F(1,2),2,D[0]//2))
    s=len(D);n=s+t;S=set()
    maxd=4 if n<=16 else 3
    mind=2 if D[0]%2==0 else 1 if sum(D)-3*z else 3
    for a,b,c in product(range(maxd+1),repeat=3):
        if a+b+c>maxd or a>s or b+c>t or (c and a<mind) or (b and s-a<mind):continue
        g=a-b+c;q=F(a+b+c)-F(g*g,n)
        if q>3:continue
        for H in {sum(I)for I in combinations(D,a)}:
            if D[0]%2==0:
                S.add((q,F(t*a+s*(b-c),n),g,H+2*(b-c)))
                continue
            for lp,ln in product(range(b+1),range(c+1)):
                if lp+ln<=z and b+c-lp-ln<=t-z and (ln==0 or a>=3) and (lp==0 or s-a>=3):
                    S.add((q,F(t*a+s*(b-c),n),g,H+b-c+2*(lp-ln)))
    return tuple(S)

@cache
def mixed(P):
    if not P:return {(F(0),F(0),(),())}
    return {(a+x,b+y,(g,)+sig,(h,)+j)for a,b,g,h in loc(P[0]) for x,y,sig,j in mixed(P[1:])if a+x<=3}

def analyze(P,given):
    u=F(15,2)-sum(map(center,P))
    B=lcm(4,*(len(D)+t for typ,D,t,z in P if typ=='O'))
    L=B*B*u.numerator
    assert L%4==0
    V=[];hw=defaultdict(set)
    cuts=tuple(D[0]*(40-D[0]) if typ=='A' else 40*sum(D)-sum(x*x for x in D)-(4*t if D[0]%2==0 else t+8*z) for typ,D,t,z in P)
    cut=sum(cuts)
    for a,b,g,h in mixed(P):
        if sum(h)%2 or not 0<=sum(h)<=36:continue
        tau=3-a-(1-b)**2/u
        if tau<0:continue
        assert (tau*L).denominator==1
        v=(int(b*B),int(tau*L),g,int((1-b)**2/u*L));V.append(v);hw[v].add(h)
    V=sorted(set(V))
    no=[i for i,q in enumerate(V)if q[1]==0]
    Y=[i for i,q in enumerate(V)if q[1]>0]
    anchors=[]
    ncoeff=[L//(len(D)+t) if typ=='O' else 0 for typ,D,t,z in P]
    hpar=[(D[0]//2+1)%2 * (L//4) if typ=='A' else 0 for typ,D,t,z in P]
    attach=[i for i,c in enumerate(P)if c[0]=='A']
    alpha=u.denominator
    def candidates(i,j):
        b,x,g,_=V[i];a,y,h,_=V[j]
        v=-(B-a)*(B-b)*alpha+sum(c*d*e for c,d,e in zip(ncoeff,g,h))
        delta=False
        for k in attach:
            if g[k]*h[k]==2:v-=L//2
            if g[k]==h[k]==2: v-=hpar[k];delta=True
        s=L//2 if delta else L
        w=isqrt(x*y)
        v=(v+w)%s-w
        return range(v,w+1,s)
    mean=(220-40*u)*B
    @cache
    def cand(i,j):return tuple(candidates(i,j))
    def viable(Z):
        if not Z:return False
        if min(min(map(sum,hw[V[i]])) for i in Z)*220>cut or max(max(map(sum,hw[V[i]])) for i in Z)*220<cut:return False
        A=sorted({V[i][0] for i in Z})
        if not 220*A[0]<=mean<=220*A[-1] or mean.denominator!=1 or max(V[i][1]for i in Z)*220<30*L:return False
        d=gcd(*(v-A[0]for v in A))
        if d and (int(mean)-220*A[0])%d:return False
        if not all(any(V[i][2][k]==2 for i in Z) for k in attach):return False
        if 220*min(V[i][3] for i in Z)>34*L+F(4,5)*u*L:return False
        if 220*max(V[i][3] for i in Z)<(10+4*u)*L:return False
        return True
    def maximal(M):
        def rec(R,P,Q):
            if not(P or Q):
                yield R
                return
            m=max(P|Q,key=lambda j:len(P&M[j]))
            for j in list(P-M[m]):
                yield from rec(R+[j],P&M[j],Q&M[j])
                P.remove(j);Q.add(j)
        return rec([],set(range(len(M))),set())
    cnt=0;clct=0;passed=0;mom=set();anchors=0
    Z=range(len(V));MIX=[tuple(cand(i,j)for j in Z)for i in Z]
    for ni,i in enumerate(Y):
      x=V[i][1]
      for nj,j in enumerate(Y[ni:],ni):
        y=V[j][1]
        for t in MIX[i][j]:
          d1=x*y-t*t
          if d1<=0:continue
          E2=[]
          for a in Z:
            w=V[a][1]
            for u0,v0 in product(MIX[i][a],MIX[j][a]):
              if y*u0*u0-2*t*u0*v0+x*v0*v0<=d1*w:E2.append((a,u0,v0))
          if not viable([a for a,u0,v0 in E2]):continue
          for k,r,s in E2:
            if k<j:continue
            z=V[k][1]
            det=d1*z-y*r*r+2*t*r*s-x*s*s
            if det<=0:continue
            anchors+=1
            D=(y*z-s*s,x*z-r*r,d1,r*s-t*z,t*s-y*r,t*r-x*s)
            aa,bb,cc,ab,ac,bc=D
            def mul(o):
                a,b,c=o;return (aa*a+ab*b+ac*c,ab*a+bb*b+bc*c,ac*a+bc*b+cc*c)
            E=[]
            for a,u0,v0 in E2:
                for w0 in MIX[k][a]:
                    o=(u0,v0,w0);o2=mul(o)
                    if max(map(abs,o2))<=det and sum(v*w for v,w in zip(o,o2))==det*V[a][1]:
                        E.append((a,o,o2))
            if not viable([a for a,_,_ in E]):continue
            cnt+=1
            M=[set()for e in E]
            for ei,(a,o,_) in enumerate(E):
                for ej,(b,_,w) in enumerate(E[:ei]):
                    d=sum(x*y for x,y in zip(o,w))
                    if d%det==0 and d//det in MIX[a][b]: M[ei].add(ej);M[ej].add(ei)
            for I in maximal(M):
                clct+=1
                if not viable([E[q][0]for q in I]):continue
                passed+=1
                T=tuple(sorted(set((
                    V[a][0],V[a][3],V[a][1],F(u0*u0,x),F((x*v0-t*u0)**2,x*d1),
                    tuple(min(g[j]for g in hw[V[a]])for j in range(len(P))),tuple(max(g[j]for g in hw[V[a]])for j in range(len(P))),u0,v0,w0)
                    for q in I for a,(u0,v0,w0),_ in [E[q]])))
                mom.add(T)
    duals=[]
    for idx,A in enumerate(sorted(mom)):
        d=given[idx]
        assert verify(A,u,mean,L,cuts,d)
        duals.append(d)
    assert len(given)==len(duals)
    return {'row':P,'low_types':len(V),'independent_anchors':anchors,
            'anchors_after_easy_bounds':cnt,'cliques':clct,'cliques_after_easy_bounds':passed,
            'moment_sets':len(mom),'direct_count':sum(x is None for x in duals),'duals':duals}

source=Path(sys.argv[1])
keep=json.loads((source/'input.json').read_text())
out=[];rest={}
prior=json.loads(gzip.decompress((source/'fast.json.gz').read_bytes()))['excluded_rank63']
for key,rows in keep.items():
    for row in rows:
        p=tuple((typ,tuple(D),t,z)for typ,D,t,z in row)
        if sum(map(rank,p))==63:out.append(analyze(p, prior[len(out)]['duals']))
        else:rest.setdefault(key,[]).append(row)
assert len(out)==7
assert sum(len(x)for x in rest.values())==212
assert max(sum(map(rank,row)) for rows in rest.values() for row in rows)==62
record={'excluded_rank63':out,'remaining_abstract_rows':rest}
print(json.dumps(record,sort_keys=True,indent=2))
assert json.loads(gzip.decompress((source/'fast.json.gz').read_bytes()))==json.loads(json.dumps(record))
