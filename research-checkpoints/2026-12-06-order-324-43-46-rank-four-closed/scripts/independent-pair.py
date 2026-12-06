from pathlib import Path
import sys

def bits(i,j,p):
    D=(43,46)
    d,e=D[i],D[j]
    if (108*p+1728)%324:
        return ()
    def x(d):
        # Derive the middle projection by subtracting the scaled least
        # projection from the identity on the modes except the top mode.
        return 324*30*(48-d)-(324*(d*d-83*d+1728)-1728)-48*30
    def y(d):
        return 324*(d*d-41*d+216)-216
    k0=(108*p+1728)//324
    allowed=[]
    for z in (0,1):
        k=k0+(d+e-84)*z
        if not max(0,d+e-2*z-322)<=k<=min(d,e)-z:
            continue
        mid=324*30*z-108*p-48*30
        top=324*(k+(42-d-e)*z)-216
        if mid*mid<=x(d)*x(e) and top*top<=y(d)*y(e):
            allowed.append(z)
    return allowed

table={(i,j,p,z) for i,j in ((0,0),(0,1),(1,1)) for p in range(-62,63) for z in bits(i,j,p)}
actual={tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()}
assert table==actual
pal={p for i,j,p,z in table if i==j==1}
excluded=total=0
with Path(sys.argv[2]).open() as f:
    for line in f:
        x=line.split(maxsplit=16)
        assert len(x)==17
        total+=1
        excluded+=any(int(x[i*4+j]) not in pal for i in range(4) for j in range(i+1,4))
assert total==147439
print(f'750 exact adjacency-state comparisons passed ({len(table)} allowed).')
print(f'{excluded} of {total} bases have an impossible anchor pair.')
