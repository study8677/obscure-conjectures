"""Additional exact necessities for a one-dimensional integer-root eigenspace."""
from itertools import product
from math import gcd,isqrt
import re,ast,sys

def neighbor_pattern(t,types,n,A,B,sgn,j):
    deg,val,mul,diag=t
    allowed=[]
    for q in types:
        ed,ev,en,other=q
        cap=en-(t==q)
        if cap==0:
            allowed.append((range(1),ev))
            continue
        magnitude=isqrt(diag*other)
        assert magnitude*magnitude==diag*other
        off=magnitude if val*ev>=0 else -magnitude
        cod=sgn*off+B
        if cod%n:
            return False
        possible=[]
        for edge in (0,1):
            common=cod//n-(A-deg-ed)*edge
            mini=max(0,deg+ed-2*edge-(n-2))
            maxi=min(deg,ed)-edge
            if mini<=common<=maxi:
                possible.append(edge)
        if not possible:
            return False
        counts=(range(cap+1) if len(possible)==2 else [possible[0]*cap])
        allowed.append((counts,ev))
    dp={(0,0)}
    for counts,ev in allowed:
        dp={(u+w,v+w*ev) for u,v in dp for w in counts if u+w<=deg}
        if not dp:return False
    return (deg,(deg-j)*val) in dp

def separator(tset,n,A,B,sign,j):
    # Eigenvector labels -1,0,+1, with both nonzero signs on
    # the same degree class and uniform magnitude.
    if j>0 and {t[1] for t in tset}=={-1,0,1}:
        neg=next(t for t in tset if t[1]==-1)
        pos=next(t for t in tset if t[1]==1)
        zero=next(t for t in tset if t[1]==0)
        assert neg[0]==pos[0] and neg[3]==pos[3]
        num=B-sign*neg[3]
        if num%n:return 'ZERO_SUPPORT_CONGRUENCE'
        nonedge=num//n
        edge=nonedge-(A-2*neg[0])
        # If adjacent, common support neighbors cannot exceed the
        # two opposite-neighbor counts minus two. Zero neighbors
        # are bounded by the smaller of the two z=j-2o values.
        if not 0<=edge<=j-2:
            if j>zero[2] or (neg[2]+pos[2])*j>zero[0]*zero[2]:
                return 'ZERO_SUPPORT_EDGE_CAPACITY'
            # No opposite edges. Nonzero vertices still need j
            # zero neighbors; every zero vertex needs sign balance.
            if nonedge==0:return 'ZERO_SUPPORT_SEPARATOR'
    # Orient rank-one eigenvector so there are exactly the three labels -a,a,b.
    for orient in (1,-1):
        types=sorted([(v*orient,d,k,m) for d,v,k,m in tset])
        if len(types)!=3:continue
        (neg,d1,c1,m1),(mid,d2,c2,m2),(top,d3,c3,m3)=types
        if not (0<mid<top and neg==-mid and j>0):continue
        # A bottom-to-top edge is impossible if (a+b)>j*a.
        if mid+top<=j*mid:continue
        # All bottom neighbors are bottom or middle. The equation forces
        # exactly j/2 middle neighbors at every bottom vertex.
        if j%2 or c1*(j//2)>c2*d2:
            return 'BOTTOM_CAPACITY'
        off=-isqrt(m1*m3)
        # For nonadjacent vertices the common-neighbor count is this number.
        if sign*off+B!=0:continue
        # Then each middle vertex has a bottom neighbor, forbidding all its
        # top edges; every top needs a middle neighbor since j>0.
        return "ZERO_COMMON_SEPARATOR"
    return None

def screen(n,d,e,j,A,B,u,H):
    if u!=1:return 'NOT_RANK_ONE',[]
    c=(j*j-A*j+B)
    sgn=(c>0)-(c<0)
    assert sgn
    ds=[sgn*(n*(v*v+v-A*v)+(n-1)*B) for v in (d,e)]
    assert min(ds)>=0
    p,q=ds
    if not p and not q:return 'ZERO_PROJECTOR',[]
    z=isqrt(p*q)
    if z*z!=p*q:return 'NONSQUARE',[]
    if p and q:
        g=gcd(p,z); a,b=p//g,z//g
    elif p:a,b=1,0
    else:a,b=0,1
    gl,gh=n-H,H
    signed=[]
    separated=[]
    capacity=[]
    support=[]
    for l,h in product(range(gl+1) if p else [gl],range(gh+1) if q else [gh]):
        if a*(2*l-gl)+b*(2*h-gh)!=0:continue
        types=tuple((dv,val,cnt,diag) for dv,val,cnt,diag in
                    [(d,a,l,p),(d,-a,gl-l,p),(e,b,h,q),(e,-b,gh-h,q)] if cnt)
        if all(neighbor_pattern(t,types,n,A,B,sgn,j) for t in types):
            sep=separator(types,n,A,B,sgn,j)
            if sep=="ZERO_COMMON_SEPARATOR":
                separated.append((l,h))
            elif sep and sep.startswith("ZERO_SUPPORT_"):
                support.append((sep,l,h))
            elif sep=="BOTTOM_CAPACITY":
                capacity.append((l,h))
            else:
                signed.append((l,h))
    if signed:return 'KEPT',signed
    if separated and capacity:return 'MIXED_CLOSURE',[separated,capacity]
    if separated:return 'ZERO_COMMON_SEPARATOR',separated
    if capacity:return 'BOTTOM_CAPACITY',capacity
    if support:return 'ZERO_SUPPORT_CLOSURE',support
    return 'NO_SIGN_NEIGHBORS',[]

def read(paths):
    rows={}
    for f in paths:
        for line in open(f):
            if ' quadratic ' not in line:continue
            m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) quadratic (\(.*?\)) (\(.*?\)) (\d+)\n',line)
            assert m,line
            n,d,e=map(int,m.groups()[:3]);j,A,B=ast.literal_eval(m[4]);u,r,rr=ast.literal_eval(m[5]);H=int(m[6])
            assert r==rr
            k=(n,d,e,j,A,B,u,H)
            rows[k]=line
    return sorted(rows)
if __name__=='__main__':
    for row in read(sys.argv[1:]):
        flag,detail=screen(*row)
        print(*row,flag,detail)
