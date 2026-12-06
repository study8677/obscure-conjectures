import ast,gzip,hashlib,json,sys
from pathlib import Path
from frame import frame,hs,layouts

c=Path(sys.argv[1]);raw=gzip.decompress((c/"input.txt.gz").read_bytes())
assert hashlib.sha256(raw).hexdigest()==(c/"input.sha256").read_text().strip()
H=[]
for l in raw.splitlines():
    _,s=l.decode().split(' ',1)
    a,b,*_=ast.literal_eval(s);b=dict(b)
    assert dict(a)=={14:61,18:61} and b.keys()<=set(hs)
    H.append([b.get(h,0)for h in hs])
assert len(H)==35
for j,(W,J) in enumerate(layouts):
    A,B,E,rows,P=frame((W,J),2)
    # Clique contrasts (K13, K9) and two exceptional pair-contrast subspaces.
    for i,N,high in ((0,13,1),(1,9,1),(2,10,2),(3,10,2)):
        if high==1:
            v=[r[i+1]*(N-r[i+1])for r in P]
            dimension_scaled=N*(N-1)
        else:
            v=[5*int(r[i+1]==5)for r in P]
            dimension_scaled=4*5
        rows.extend(((v,(25-high)*dimension_scaled),
                     ([-x for x in v],-(7-high)*dimension_scaled)))
    X=A+[r for r,b in rows];D=[b for r,b in rows]
    F=set()
    for l in gzip.decompress((c/f"layout-{j}.jsonl.gz").read_bytes()).splitlines():
        i,dirs,Y=json.loads(l)
        assert not dirs
        assert type(i)is int and 0<=i<len(H) and i not in F
        assert len(dict(Y))==len(Y)
        assert all(type(t)is int and type(y)is int and 0<=t<len(X) and
                   (t<E or y>=0) for t,y in Y)
        d=B+H[i]+D
        assert sum(d[t]*y for t,y in Y)<0
        assert all(sum(X[t][k]*y for t,y in Y)>=0 for k in range(len(P)))
        F.add(i)
    assert F==set(range(len(H)))
print("140 exact certificates exclude the last 35 cut-1952 histograms in all four layouts.")
