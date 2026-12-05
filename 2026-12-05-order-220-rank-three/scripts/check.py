"""Exact integer-lattice and support checks for the rank-three basis census."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from sys import argv,stdin
from hashlib import sha256

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def egcd(a,b):
    x,y,z,w=1,0,0,1
    while b:
        q,r=divmod(a,b);a,b=b,r;x,y,z,w=z,w,x-q*z,y-q*w
    return (a,x,y) if a>=0 else (-a,-x,-y)

def member(cols,rhs):
    # Unimodular column gcd elimination, last row to first.
    cols=list(map(list,cols)); rhs=list(rhs)
    for i in reversed(range(len(rhs))):
        j=next((j for j,c in enumerate(cols) if c[i]),None)
        if j is None:
            if rhs[i]: return False
            continue
        p=cols.pop(j)
        for j,q in enumerate(cols):
            a,b=p[i],q[i]
            if not b:continue
            g,u,v=egcd(a,b)
            assert u*a+v*b==g and g>0
            p,cols[j]=([u*x+v*y for x,y in zip(p,q)],
                       [(-b//g)*x+(a//g)*y for x,y in zip(p,q)])
        q,r=divmod(rhs[i],p[i])
        if r:return False
        rhs=[x-q*y for x,y in zip(rhs,p)]
    return not any(rhs)

def maximal(allowed,basis):
    p=set(range(len(allowed)))-set(basis)
    for i in basis:p&=allowed[i]
    def rec(r,p,x):
        if not p and not x:
            yield tuple(sorted(r));return
        u=max(p|x,key=lambda j:len(p&allowed[j]))
        for v in sorted(p-allowed[u]):
            yield from rec(r|{v},p&allowed[v],x&allowed[v])
            p.remove(v);x.add(v)
    yield from rec(set(basis),p,set())

label=int(argv[1])
lo,hi,S,scale,roots=(150,70,560,1,(2,22,30)) if label==26 else (100,120,3700,4,(8,33,45))
pairs=list(combinations_with_replacement(range(3),2))
h=sha256();n=bad=clic=surv=0
for line in stdin:
    h.update(line.encode())
    a=list(map(int,line.split()));D,k,nl,nh=a[9:13]
    assert len(a)==13+3*(nl+nh)
    G=[tuple(a[3*j:3*j+3]) for j in range(3)]
    v=[tuple(a[j:j+3]) for j in range(13,len(a),3)]+G
    t=[0]*nl+[1]*nh+[0]*k+[1]*(3-k)
    rhs=[lo,hi,0,0,0,*[S*G[j][l] for j,l in pairs]]
    cols=[[int(d==0),int(d==1),*w,*[w[j]*w[l] for j,l in pairs]] for w,d in zip(v,t)]
    n+=1
    if not member(cols,rhs):
        bad+=1;continue
    print('lattice-compatible basis',n-1,G)
    a0,b,c=G[0];_,d,e=G[1];_,_,f=G[2]
    adj=[[d*f-e*e,c*e-b*f,b*e-c*d],[c*e-b*f,a0*f-c*c,b*c-a0*e],[b*e-c*d,b*c-a0*e,a0*d-b*b]]
    assert D==dot(G[0],adj[0]) and D>0
    Q=[tuple(dot(row,x) for row in adj) for x in v]
    def modes(i,j):
        p=F(dot(v[i],Q[j]),D*scale);du=label+t[i];dv=label+t[j]
        a,mid,top=roots
        for edge in (0,1):
            cg=p+(du+dv-mid-top)*edge+F(mid*top,220)
            if cg.denominator!=1 or not 0<=cg<=min(du,dv)-edge:continue
            for b,c in ((roots[1],roots[2]),(roots[0],roots[2]),(roots[0],roots[1])):
                z=F(b*c,220)
                duu=du*du+du-(b+c)*du+b*c-z
                dvv=dv*dv+dv-(b+c)*dv+b*c-z
                if (cg-(du+dv-b-c)*edge-z)**2>duu*dvv:break
            else:return True
        return False
    m=len(cols);B=set(range(m-3,m));E=[set() for _ in cols]
    for i,j in combinations(range(m),2):
        if modes(i,j):E[i].add(j);E[j].add(i)
    if any(j not in E[i] for i,j in combinations(sorted(B),2)):continue
    for sel in maximal(E,B):
        ok=member([cols[i] for i in sel],rhs)
        print('maximal support',sel,'integer lattice',ok)
        clic+=1
        if ok:surv+=1
print('bases',n,'lattice failures',bad,'maximal supports checked',clic,'survivors',surv)
print('basis census sha256',h.hexdigest())
assert n>0 and not surv
