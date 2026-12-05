from fractions import Fraction as Q
from itertools import combinations
from math import gcd,isqrt
import json

def populations(n,k):
    if k==1: yield (n,);return
    for a in range(n+1):
        for tail in populations(n-a,k-1):yield (a,)+tail

out=[]
for d,e,j,a,b,m0,m1 in [(11,14,1,9,16,62,79),(33,34,8,24,36,19,122)]:
    n=144
    H=Q(2*j+m0*a+m1*b-n*d,e-d)
    assert H.denominator==1 and 0<H<n
    H=int(H);S=(j-a)*(j-b);c=Q(a*b,n);k=2*e-a-b
    norms=[v*v+v-(a+b)*v+a*b-c for v in (d,e)]
    assert norms[0]==0 and norms[1].denominator==1
    q=int(norms[1]);cases=[]
    for p in range(q):
        det=q*q-p*p;u=det
        while (g:=gcd(u,S))>1:u//=g
        if isqrt(u)**2!=u:
            cases.append([p,'SQUARECLASS',u]);continue
        dirs=[(s,t) for s in range(q+1) for t in range(-q,q+1)
              if (s>0 or t>0) and q*(s*s+t*t)-2*p*s*t==q*det]
        terms=[(s*s,s*t,t*t) for s,t in dirs]
        sols=[]
        for m in populations(H,len(dirs)):
            values=tuple(sum(x*y for x,y in zip(m,line)) for line in zip(*terms))
            if values!=(S*q,S*p,S*q):continue
            incompatible=[]
            for i,h in combinations(range(len(dirs)),2):
                if not (m[i] and m[h]):continue
                s,t=dirs[i];u,v=dirs[h]
                ip=Q(q*(s*u+t*v)-p*(s*v+t*u),det)
                if ip.denominator!=1:incompatible.append([i,h,str(ip)])
            if incompatible:sols.append([m,'NONINTEGRAL',incompatible]);continue
            assert p==0 and dirs==[(0,q),(q,0)] and m==(H//2,H//2)
            assert H%4==0 and -q+c<0 and k>0 and q+c+k<H//4
            sols.append([m,'COMMON_NEIGHBORS',[H//4,str(q+c+k)]])
        cases.append([p,'MOMENT_PROFILES',dirs,sols])
    out.append({'degrees':[d,e],'scale':S,'high_count':H,'norm':q,'cases':cases})
print(json.dumps(out,indent=2,sort_keys=True))
