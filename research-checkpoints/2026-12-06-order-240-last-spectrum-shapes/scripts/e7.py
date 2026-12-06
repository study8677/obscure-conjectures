from root_data import root_data,matvec,dot,low_dual
import sys,json
A,scale,H,_=root_data(7);Y=low_dual(A,scale,H)
known={(24,45):(8,17),(27,1):(0,9)}
seen=set()
for q in json.load(open(sys.argv[1])):
    R=q['roots'];S=[matvec(A,r) for r in R]
    E=[{i for i,s in enumerate(S) if dot(r,s)==1} for r in R]
    if any(len(z)<14 for z in E):continue
    name=q['n'],q['orbit']
    i,j=known[name]
    M=[]
    for y in Y:
        w=[dot(r,y) for r in R]
        if any(x not in (0,1) for x in w):continue
        m={i for i,x in enumerate(w) if x}
        if m and all(len(E[i]&m)<=23 for i in m):M.append(m)
    assert all(i not in m or j in m for m in M)
    need=38-len(E[i])
    cap=(28 if j in E[i] else 22)-len(E[i]&E[j])
    assert need==cap+8
    print(name,i,j,'required',need,'cap',cap)
    seen.add(name)
assert seen==known.keys()
