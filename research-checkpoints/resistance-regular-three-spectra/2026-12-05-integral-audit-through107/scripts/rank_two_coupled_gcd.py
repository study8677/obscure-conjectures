"""Exact rank-two profile cooccurrence and coupled moment test."""
from fractions import Fraction as F
import ast,sys,json
from collections import Counter
from itertools import product
from math import gcd,isqrt,lcm
from rank_two_integral_moments import moments_of_basis

def solve_linear(columns,y,bounds):
    mat=[[F(v) for v in x]+[F(b)] for x,b in zip(zip(*columns),y)]
    piv=[];k=0
    for j in range(len(columns)):
        i=next((i for i in range(k,len(mat)) if mat[i][j]),None)
        if i is None:continue
        mat[k],mat[i]=mat[i],mat[k]
        q=mat[k][j];mat[k]=[x/q for x in mat[k]]
        for i in range(len(mat)):
            if i!=k and mat[i][j]:
                q=mat[i][j];mat[i]=[x-q*y for x,y in zip(mat[i],mat[k])]
        piv.append(j);k+=1
    if any(not any(v[:-1]) and v[-1] for v in mat):return 'INCONSISTENT',None
    if len(piv)<len(columns):
        fs=[j for j in range(len(columns)) if j not in piv]
        expressions=[]
        for i,j in enumerate(piv):
            t=[mat[i][-1],*[-mat[i][f] for f in fs]]
            scale=lcm(*(x.denominator for x in t))
            wr=[int(x*scale) for x in t]
            div=gcd(scale,*wr[1:])
            if wr[0]%div:
                return 'NO_INTEGER_CONGRUENCE',None
            expressions.append((j,scale,wr))
        if len(fs)>2:return 'FREE',None
        def ceil(x,y):return -((-x)//y)
        for x in range(bounds[fs[0]][0],bounds[fs[0]][1]+1):
            ly,hy=bounds[fs[1]] if len(fs)==2 else (0,0)
            reduced=[]
            for j,D,c in expressions:
                l,h=bounds[j]
                num=c[0]+x*c[1]
                co=c[2] if len(fs)==2 else 0
                if co>0:ly=max(ly,ceil(l*D-num,co));hy=min(hy,(h*D-num)//co)
                elif co<0:ly=max(ly,ceil(num-h*D,-co));hy=min(hy,(num-l*D)//(-co))
                elif not l*D<=num<=h*D:break
                if ly>hy:break
                reduced.append((j,D,num,co))
            else:
                for y in range(ly,hy+1):
                    if any((v+y*c)%D for _,D,v,c in reduced):continue
                    # Conservatively leave open upon the first feasible solution.
                    return 'FREE',None
        return 'NO_INTEGER_FREE',None
    return 'UNIQUE',[mat[i][-1] for i in range(len(columns))]

def analyze(n,d,e,roots,ms,H,j):
    i=roots.index(j);assert ms[i]==2
    x,y=[a for k,a in enumerate(roots) if k!=i]
    D0=(j-x)*(j-y);sgn=(D0>0)-(D0<0)
    A=x+y;B=x*y;g=gcd(n,B);K=n//g;S=K*abs(D0)
    a,b=[sgn*(K*(v*v+v-A*v+B)-B//g) for v in (d,e)]
    if min(a,b)<=0:return False,{"reason":"ZERO_DIAGONAL"}
    cert=[]; opened=False
    for p in range(-isqrt(a*b-1),isqrt(a*b-1)+1):
        D=a*b-p*p; rem=D
        while (g:=gcd(rem,S))>1:rem//=g
        if isqrt(rem)**2!=rem:cert.append([p,'SQUARECLASS',D,rem]);continue
        r=moments_of_basis(a,b,p,S,n-H,H)
        if r:cert.append([p,*r]);continue
        pairs=[]
        for col,q in enumerate((a,b)):
            for s in range(-isqrt(a*q),isqrt(a*q)+1):
                for t in range(-isqrt(b*q),isqrt(b*q)+1):
                    if (s>0 or s==0 and t>0) and b*s*s-2*p*s*t+a*t*t==D*q:
                        pairs.append(((col,s,t),(col,-s,-t)))
        def allow(u,v):
            c,s,t=u;f,h,k=v;du=(d,e)[c];dv=(d,e)[f]
            num=b*s*h-p*(s*k+t*h)+a*t*k
            if num%D:return False
            z=sgn*(num//D)+B//g
            if z%K:return False
            return any(max(0,du+dv-2*w-(n-2))<=z//K-(A-du-dv)*w<=min(du,dv)-w for w in (0,1))
        if len(pairs)>12 or any(allow(*two) for two in pairs):
            cert.append([p,'UNHANDLED_PAIR_TYPES',len(pairs)]);opened=True;continue
        hist=Counter(); witness=[]
        for pts in product(*pairs):
            bases=[(0,a,p),(1,p,b)]
            if not all(v in pts for v in bases):
                hist['MISSING_BASIS']+=1;continue
            c=[(1-f,f,s,t,s*s,s*t,t*t) for f,s,t in pts]
            bounds=[(int(t in bases),(n-H,H)[t[0]]) for t in pts]
            state,z=solve_linear(c,(n-H,H,0,0,S*a,S*p,S*b),bounds)
            if z is None:
                hist[state]+=1;continue
            if any(v<0 or v.denominator!=1 for v in z) or any(z[pts.index(v)]<1 for v in bases):
                hist['BAD_POPULATION']+=1;continue
            occupied=[v for a,v in zip(z,pts) if a]
            if any(not allow(u,v) for i,u in enumerate(occupied) for v in occupied[i+1:]) or any(z[pts.index(v)]>1 and not allow(v,v) for v in occupied):
                hist['BAD_PAIR']+=1;continue
            witness.append(tuple((t,int(i)) for t,i in zip(pts,z) if i));hist['RETAIN']+=1
        if hist['FREE'] or hist['RETAIN']:opened=True
        cert.append([p,len(pairs),sorted((k,v) for k,v in hist.items() if v),witness])
    return not opened,{'norms':[a,b],'scale':S,'cases':cert}
if __name__=='__main__':
    for line in open(sys.argv[1]):
        row=ast.literal_eval(line.rsplit(' RETAIN',1)[0])
        n,d,e,roots,ms,H=row
        outcomes=[]
        for j,k in zip(roots,ms):
            if k!=2:continue
            ok,cert=analyze(*row,j)
            outcomes.append([j,cert])
            if ok:
                print(json.dumps([row,'CLOSED',outcomes[-1]],separators=(',',':')),flush=True)
                break
        else:
            print(json.dumps([row,'RETAIN',outcomes],separators=(',',':')),flush=True)
