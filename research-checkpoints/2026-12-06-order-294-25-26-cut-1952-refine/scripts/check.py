import ast,hashlib,json,sys
from pathlib import Path
from frame import frame,hs,layouts

p,checksum,c,out=map(Path,sys.argv[1:])
b=p.read_bytes()
assert hashlib.sha256(b).hexdigest()==checksum.read_text().strip()
X=[ast.literal_eval(l.split(' ',1)[1]) for l in b.decode().splitlines()]
assert len(X)==594
H=[]
for a,d,*_ in X:
    assert dict(a)=={14:61,18:61}
    d=dict(d)
    assert d.keys()<=set(hs)
    H.append([d.get(h,0)for h in hs])
C={i:set()for i in range(len(layouts))}
for j,cap,F in json.loads(c.read_text()):
    assert 0<=j<len(layouts) and 1<=cap<=8
    A,B,E,rows,P=frame(layouts[j],cap)
    A.extend(a for a,_ in rows)
    r=[d for _,d in rows]
    rows0=len(B); rows1=rows0+len(hs)
    for y in F:
        assert len(dict(y))==len(y)
        assert all(type(i)is int and type(v)is int and 0<=i<len(A)
                   and (i<E or v>=0) for i,v in y)
        assert all(sum(A[i][k]*v for i,v in y)>=0 for k in range(len(P)))
        f=sum(B[i]*v if i<rows0 else r[i-rows1]*v for i,v in y
              if not rows0<=i<rows1)
        z=[(i-rows0,v)for i,v in y if rows0<=i<rows1]
        C[j].update(k for k,h in enumerate(H)
                    if k not in C[j] and f+sum(h[i]*v for i,v in z)<0)
hit=set.intersection(*C.values())
lines=b.splitlines(keepends=True)
out.write_bytes(b"".join(l for k,l in enumerate(lines)if k not in hit))
print("Individual-layout exclusions:",[len(v) for v in C.values()])
print(f"All layouts excluded for {len(hit)}; {len(H)-len(hit)} remain.")
