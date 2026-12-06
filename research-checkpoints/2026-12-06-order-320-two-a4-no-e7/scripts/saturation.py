from sys import argv
from itertools import combinations
from lowdata import A,H,adj,types,dot,matvec
neg=[{j for j in range(len(types)) if dot(t[3],matvec(H,types[j][3]))<0}
     for t in types]
N=0
for line in open(argv[1]):
    M=int(line.strip(),16); assert M.bit_count()==18
    verts=[i for i in range(27) if M>>i&1]
    avail=[i for i,(bad,yes,cap,k) in enumerate(types) if not bad&M]
    forced=set()
    for i in verts:
        bucket=[j for j in avail if types[j][1]>>i&1]
        k=38-(adj[i]&M).bit_count()
        if sum(types[j][2] for j in bucket)==k:forced.update(bucket)
    assert any(neg[i]&forced for i in forced),hex(M)
    N+=1
assert N==7920
print('37/38: all',N,'capacity survivors contain incompatible saturated projections')
