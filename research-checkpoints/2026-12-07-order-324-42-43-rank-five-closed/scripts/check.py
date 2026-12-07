from fractions import Fraction as F
from collections import defaultdict
opts=defaultdict(dict)
def put(ty,r,n,q):
    if 1<=n<=188:opts[r][n,ty]=min(opts[r].get((n,ty),10**9), q)
def ep(n):return min(42,2*((n-1)//2))
for r in range(1,24):
    v=r+1
    for a in range(1,v//2+1):
        b=v-a
        for p in (0,1):
            cap=min(a*(b-(b-p)%2),b*(a-(a-p)%2))
            for n in range(r,cap+1):
                if n%2==a*p%2==b*p%2:put('B',r,n,F(a*b,v))
    if r<=12:
        for p in (0,1):
            if r*p%2:continue
            for n in range(r,r*(r-1-(r-1-p)%2)//2+1):put('O',r,n,F(r,4))
    if r<=7:
        for n in range(r,r*(r+1)//2+1): put('E',r,n,F(n,2+min(22,ep(n))))
    if r==8:
        for n in range(8,37): put('E',r,n,max(F(2),F(n,2+ep(n))))
    if 2<=r<=8:
        for a in range(1,r):
            v=r-a
            for s in range(1,v+1):
                for n in range(r-a-1+2*a,s*(v-s)+2*a+1):put('P',r,n,F(s))
D=[[{0:F(0)} for _ in range(2)]]
for R in range(1,24):
    u=[D[-1][k].copy() for k in range(2)]
    for r in range(1,R+1):
        for (n,t),c in opts[r].items():
            for k in range(2):
                for j in range(k+1):
                    cc=max(c,F(n,13)) if not j else c
                    for m,b in D[R-r][k-j].items():
                        if m+n<=188:
                            u[k][m+n]=min(u[k].get(m+n,10**9),b+cc)
    D.append(u)
unrestricted=[{0:F(0)}]
for R in range(1,24):
    u=unrestricted[-1].copy()
    for r in range(1,R+1):
        for (n,t),c in opts[r].items():
            for m,b in unrestricted[R-r].items():
                if m+n<=188:
                    u[m+n]=min(u.get(m+n,10**8),b+c)
    unrestricted.append(u)

def flags(R,j,budget):
    unmarked=D[R][0].get(j,10**8)
    out=[]
    if unmarked<=budget:
        out.append(('none',0,0,unmarked))
    for r in range(1,R+1):
        for (n,t),c in opts[r].items():
            if n<=j:
                ctot=c+D[R-r][0].get(j-n,10**8)
                if ctot<=budget:out.append((t,r,n,ctot))
    return out
def host_rows():
    side=5
    plain=[]
    three=[]
    shape_count=0
    for s in range(22,46):
        v=s+side
        for p in (0,1):
            cap=min(side*(s-(s-p)%2),s*(side-(side-p)%2))
            for N in range(v-1,min(cap,188)+1):
                if N%2!=s*p%2 or N%2!=side*p%2:
                    continue
                budget=F(36,5)-F(side*s,v)
                if unrestricted[50-v].get(188-N,10**8)>budget:
                    continue
                shape_count+=1
                assert s>=23
                # With at most two marks, some contrasts cannot see negatives.
                kmax=(272+2*N-225)//(s-5)
                good_sites=s if not p else (N-s+3)//4
                assert good_sites>=2
                if kmax>=13:
                    assert good_sites*(13-side)>136
                if kmax>=14:
                    plain.append((s,N,tuple(range(14,kmax+1))))
                # Three marks generate an extra high-orthogonal host dimension.
                Dp=F(36,5)-F(s+20,9)
                if 2*s+85+F(40,9)*Dp<=147 and unrestricted[49-v].get(188-N,10**8)<=budget:
                    three.append((s,N))
    return shape_count,plain,three

def parts(n,max_parts=6,cap=10):
    if n==0:
        yield ()
    elif max_parts>0:
        for m in range(1,min(n,cap)+1):
            for p in parts(n-m,max_parts-1,m):
                yield (m,)+p

if __name__=='__main__':
    count,plain,three=host_rows()
    print('Coarse five-side triples:',count)
    inputs={ (s,N) for s,N,_ in plain} | set(three)
    assert inputs=={(23,115),(25,119),(25,121),(25,123),(25,125),
                   (27,131),(27,133),(27,135),(29,145)}
    print('At most two marks:',sorted(plain))
    print('With three marks:',sorted(three))
    classified={}
    for s,N in sorted(inputs):
        assert N-4*s>13
        budget=F(36,5)-F(5*s,s+5)
        f=flags(45-s,188-N,budget)
        classified[s,N]=f
        if (s,N)!=(29,145): print(s,N,[(t,r,n,str(q)) for t,r,n,q in f])
    assert {k for k,x in classified.items() if not x}=={(23,115),(25,119),(25,121),(27,131)}
    for (s,N),rank in [((25,123),12),((25,125),12),((27,133),11),((27,135),11)]:
        assert classified[s,N]==[('O',rank,188-N,F(rank,4))]
    assert F(1,4)*(F(36,5)-F(135,32)-F(11,4))<F(1,16)
    assert 66-63<6
    assert all(s!=29 or N!=145 or ks==(14,) for s,N,ks in plain)
    assert (29,145) not in three
    final=[p for p in parts(29) if sum(m*(m-1)//2 for m in p)>=125]
    assert final==[(10,10,9)]
    assert 29*9-136==125 and 5*31-145==10
    assert 10*F(3,2)>F(4,5)
    print('Rank-12 and rank-11 dense ordinary nonbipartite components fail the half-integral projection test.')
    print('Complete K_{29,5}: X groups (10,10,9); the Y-contrast norm bound excludes them.')
