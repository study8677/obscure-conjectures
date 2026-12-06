from itertools import combinations,product
import importlib,sys,json
mode=int(sys.argv[1])
exact_system=importlib.import_module('small-final-q'+str(mode)).exact_system
def ports(n,internal,counts):
    assert len(counts)==n*(n-1)//2
    P=list(internal)
    j=n
    for (u,v),c in zip(combinations(range(n),2),counts):
        for _ in range(c):
            P.extend(((u,j),(v,j)));j+=1
    return j,0,P
def cases():
    yield (8,6,[(i,j) for i in range(6) for j in (6,7)])
    yield ports(2,[(0,1)],[5])
    yield ports(3,[(0,1)],[1,4,4])
    if mode<16:return
    if mode>=18:
        yield (12,3,[(i,3+3*j+k)for j,(u,v) in enumerate(combinations(range(3),2))for k in range(3)for i in (u,v)])
    yield ports(3,[(0,1),(1,2)],[2,3,2])
    yield ports(3,[(0,1)],[2,3,3])
    P=list(combinations(range(4),2))
    for c in product(range(5),repeat=6):
        if all(sum(x for s,x in zip(P,c)if i in s)==4 for i in range(4)):
            yield ports(4,[(0,1),(1,2),(2,3),(3,0)],c)
records=[json.loads(l)for l in open(sys.argv[2])]
for k,((d,p,I),(j,Y)) in enumerate(zip(cases(),records,strict=True)):
 assert k==j
 R=[[int(x in (u,v))for x in range(d)]for u,v in I]
 A,b,E,M,n=exact_system(R,p)
 assert len(dict(Y))==len(Y) and all(type(i)is int and type(y)is int and 0<=i<len(b) and (i<E or y>=0)for i,y in Y)
 assert sum(b[i]*y for i,y in Y)<0
 assert all(sum(A[i][c]*y for i,y in Y)>=0 for c in range(M))
print(mode,len(records),'exact integer core separators')
