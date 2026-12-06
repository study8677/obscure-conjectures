import ast,gzip,hashlib,json,sys
from math import gcd
from pathlib import Path
from frame import frame,hs,layouts

c=Path(sys.argv[1]);raw=gzip.decompress((c/"input.txt.gz").read_bytes())
assert hashlib.sha256(raw).hexdigest()==(c/"input.sha256").read_text().strip()
lines=raw.splitlines(keepends=True)
H=[]
for l in lines:
    _,s=l.decode().split(' ',1)
    a,b,*_=ast.literal_eval(s);b=dict(b)
    assert dict(a)=={14:61,18:61} and b.keys()<=set(hs)
    H.append([b.get(h,0)for h in hs])
assert len(H)==84
covered=[]
for j,(W,J) in enumerate(layouts):
    A,B,E,rows,P=frame((W,J),2)
    k=len(B)
    S=[13,9,10,10]+[12*t for t in W]+[8*t for t in J]
    L=[14,10,10,10]+[14]*len(W)+[10]*len(J)
    def direction(c,s):
        assert len(c)==k and all(type(t)is int for t in c) and gcd(*c)==1
        assert next(t for t in c if t)!=0 and type(s)is int and abs(s)==1
        a=sum(m*l*t*t for m,l,t in zip(S,L,c))
        b=sum(m*l*l*t*t for m,l,t in zip(S,L,c))
        u=sum(m*t for m,t in zip(S,c))
        x=[s*294*sum(t*r for t,r in zip(c,R[1:]))**2 for R in P]
        d=294*(25*a-b)+84*u*u if s==1 else 294*(b-7*a)-588*u*u
        return x,d
    table={}
    X=A+[r for r,b in rows];D=[b for r,b in rows]
    F=set()
    for l in gzip.decompress((c/f"layout-{j}.jsonl.gz").read_bytes()).splitlines():
        i,dirs,Y=json.loads(l)
        assert type(i)is int and 0<=i<len(H) and i not in F
        keys=[(tuple(a),s)for a,s in dirs]
        assert len(set(keys))==len(keys)
        for key in keys:
            if key not in table:table[key]=direction(*key)
        n=len(X)+len(keys)
        assert len(dict(Y))==len(Y)
        assert all(type(s)is int and type(y)is int and 0<=s<n and
                   (s<E or y>=0) for s,y in Y)
        d=B+H[i]+D
        Y1=[];z=0
        for t,y in Y:
            if t<len(X):r=X[t];v=d[t]
            else:r,v=table[keys[t-len(X)]]
            Y1.append((r,y));z+=v*y
        assert z<0 and all(sum(r[h]*y for r,y in Y1)>=0 for h in range(len(P)))
        F.add(i)
    covered.append(F)
R=set.intersection(*covered)
Path(sys.argv[2]).write_bytes(b''.join(x for i,x in enumerate(lines)if i not in R))
print("Exact layout exclusions:",[len(x)for x in covered])
print("All-layout exclusions:",len(R),"remaining:",len(lines)-len(R))
