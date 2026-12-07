from itertools import combinations_with_replacement
from collections import Counter

def psd(G):
    A=[list(x)for x in G];p=1
    for i in range(len(A)):
        d=A[i][i]
        if d<0:return False
        ix=range(i+1,len(A))
        if not d:
            if any(A[j][i]for j in ix):return False
            continue
        for j in ix:
            for k in range(i+1,j+1):
                n,r=divmod(d*A[j][k]-A[j][i]*A[k][i],p)
                assert r==0
                A[j][k]=n
        p=d
    return True

def replay():
    stats=Counter()
    slots=[(u,v)for u in range(5)for v in range(3)]
    for sizes in combinations_with_replacement(slots,4):
        if sum(u+v for u,v in sizes)!=9 or not any(v for _,v in sizes):continue
        stats['shapes']+=1
        V=[(g,s)for g,(u,v)in reversed(list(enumerate(sizes)))for s,n in ((1,u),(-1,v))for _ in range(n)]
        raw=[];G=[]
        def build(k):
            stats['prefixes']+=1
            if k==9:return True
            a,s=V[k];b0=5 if s==1 else 7
            values=[];row=[]
            def pick(j):
                if j==k:
                    new=[*row,1375-14*b0*b0]
                    stats['psd_tests']+=1
                    if not psd([*G,new]):return False
                    G.append(new);raw.append(values[:])
                    hit=build(k+1)
                    G.pop();raw.pop()
                    return hit
                b,t=V[j];b1=5 if t==1 else 7
                for z in ((1,)if s==t else(-1,3)) if a==b else (0,4):
                    if a!=b and z==4:
                        if any(V[l]==V[j] and values[l]==4 for l in range(j)):continue
                        if any(V[l]==V[k] and raw[max(j,l)][min(j,l)]==4 for l in range(k) if l!=j):continue
                    values.append(z);row.append(330*z+(-275 if a==b else 55)*s*t-14*b0*b1)
                    hit=pick(j+1);values.pop();row.pop()
                    if hit:return True
                return False
            return pick(0)
        assert not build(0),sizes
    return stats
if __name__=='__main__':print(dict(replay()))
