from collections import defaultdict
from itertools import product

def types(m):
    return [(d,r) for d in (2,4,6) for r in range(d,16-m)]
def form(d,r):
    return [0]*(6-d)+[1]*(d-1)+[r-d+1]
T=list({p for m in range(1,14) for p in types(m)})
def norm6(a,b):
    return 6*sum((x-y)**2 for x,y in zip(form(*a),form(*b)[::-1]))-(a[1]-b[1])**2
compatible={(a,b):norm6(a,b)>=144 for a,b in product(T,repeat=2)}
def partitions(s,min_count=2,max_count=6,mmax=13):
    if not s:
        if min_count<=0:yield ()
        return
    if max_count<=0 or s>max_count*mmax:return
    for m in range(min(s,mmax),0,-1):
        for tail in partitions(s-m,min_count-1,max_count-1,m):yield (m,)+tail
def examine(s,N):
    total=defaultdict(int)
    for p in partitions(s):
        counter=0
        def f(i,capacity,mass,states):
            nonlocal counter
            rem=sum(p[i:])
            if capacity+6*rem<N or mass+2*rem>186:return
            if i==len(p):
                counter+=1;return
            m=p[i]
            for t in types(m):
                d,r=t
                if i and m==p[i-1] and t<states[-1]: continue
                if not all(compatible[t,x] for x in states):continue
                f(i+1,capacity+m*d,mass+m*r,states+[t])
        f(0,0,0,[])
        if counter:total[len(p)]+=counter
    return dict(total)
def minimum_viable_edges():
    # Independently reconstruct the preceding 53-pair shape and trace screen.
    from fractions import Fraction as F
    result={}
    for s in range(22,45):
        v=s+6
        for N in range(v-1,min(188,6*(s-s%2))+1):
            if N%2:
                continue
            j=188-N
            degree=min(42,2*((j-1)//2)) if j else 0
            if F(6*s,v)+max(F(j,24),F(j,2+degree))>F(36,5):
                continue
            k=14
            MX,MY=s*k-N,270-6*k-N
            if min(MX,MY)<0 or MX+MY>272:
                continue
            upper=MX+MY+2*(MX//2+min(30,MY//2))
            if (s-6)*(k-13)>20+F(upper,v)-F(40,9)*(F(36,5)-F(6*s,v)):
                continue
            result.setdefault(s,[]).append(N)
    assert sum(map(len,result.values()))==53
    return {s:min(vals) for s,vals in result.items()}

if __name__=='__main__':
    for a,b in product((2,4,6), repeat=2):
        cutoff=4+(a==6)+(b==6)
        for x in range(cutoff):
            for y in range(cutoff-x):
                assert norm6((a,a+x),(b,b+y))<144
    rows=minimum_viable_edges()
    assert rows==dict(enumerate((130,130,132,132,140,146,154,160,168,174),22))
    for s,N in rows.items():
        assert not examine(s,N)
        print(s,N,0)
    print("No grouped profile types: smaller side <= 5")
