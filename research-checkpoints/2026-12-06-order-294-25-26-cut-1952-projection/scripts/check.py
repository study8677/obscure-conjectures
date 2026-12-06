import ast,hashlib,json,sys
from collections import Counter
from pathlib import Path
from frame import models, rhs

ledger, digest, cert, out=map(Path,sys.argv[1:])
b=ledger.read_bytes()
assert hashlib.sha256(b).hexdigest()==digest.read_text().strip()
cases=(0,9,20)
M={q:models(q) for q in cases}
assert {q:[len(x[0]) for x in r] for q,r in M.items()}=={0:[84,77],9:[90],20:[37]}
Y={q:json.loads((cert/f'dual-q{q}.json').read_text()) for q in cases}
for q in cases:
    for (P,A,E,V,bs),forms in zip(M[q],Y[q],strict=True):
        for y in forms:
            assert len(dict(y))==len(y)
            assert all(type(i) is int and type(a) is int and 0<=i<len(A)
                       and (i<E or a>=0) for i,a in y)
            assert all(sum(A[i][j]*a for i,a in y)>=0 for j in range(len(P)))
C=Counter();R=Counter()
with out.open('w') as f:
    for i,line in enumerate(b.decode().splitlines()):
        a,h,*_=ast.literal_eval(line)
        a,h=dict(a),dict(h)
        q=a.get(20,0)
        assert a=={
            0:{14:61,18:61},9:{14:60,16:11,18:42,20:9},
            20:{14:60,16:22,18:20,20:20}
        }[q]
        assert max(h)<=21
        C[q]+=1
        for (P,A,E,V,bs),forms in zip(M[q],Y[q],strict=True):
            d=rhs(h,V,bs)
            if not any(sum(d[j]*a for j,a in y)<0 for y in forms):
                R[q]+=1
                print(i,line,file=f)
                break
assert C=={0:40177,9:19442,20:99}
assert R[9]==R[20]==0
print("Input:",sorted(C.items()),"Remaining:",sorted(R.items()))
