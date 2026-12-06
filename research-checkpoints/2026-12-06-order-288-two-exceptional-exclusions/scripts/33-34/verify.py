from constraints import dot,system
import gzip,json,sys
cases=[s.split()[1:] for s in open(sys.argv[1]) if s.startswith('COMP ')]
rows=[json.loads(s) for s in gzip.open(sys.argv[2],"rt")]
assert len(cases)==len(rows)==121
for i,(case,crt) in enumerate(zip(cases,rows)):
    q,n,*z=map(int,case)
    j,m,n0,y=crt
    assert (i,q,n)==(j,m,n0) and len(z)==8*n
    g=[tuple(z[k:k+8]) for k in range(0,len(z),8)]
    A,b,nm=system(g)
    assert len(y)==len(b) and all(type(x) is int for x in y)
    assert all(x>=0 for x in y[n:])
    assert dot(y,b)<0 and all(dot(y,c)>=0 for c in A)
    print(i,q,n,nm,dot(y,b))
