from itertools import product,combinations
from math import comb,isqrt

def test(e,D,edges,half,L,K):
 N=L-e
 HH=sum(comb(x,2) for x in D)
 # half holds the newly negative ordinary positive-site labels
 h=len(half); best=(-1,None)
 for g in product(range(5),repeat=len(D)):
    if any(i is not None and g[i]>0 for i in half):continue
    a=sum(g)
    if not N-h-len(edges)-int(not h)<=a<=N-h:continue
    loss=sum(max(0,(b*c-isqrt(b*c*(4-b)*(4-c))+1)//2) for b,c in combinations(g,2))+h*a
    base=HH+sum(b*c for b,c in zip(D,g))+sum(e-(0 if i is None else D[i]) for i in half)+comb(N,2)-loss
    for z in range(1 if h else 2):
      k=N-h-a-z
      if not 0<=k<=len(edges):continue
      for sel in combinations(edges,k):
        val=base;extra=0
        for i,j in sel:
          W=D[i]+D[j]
          b=sum(max(0,x-1) for t,x in enumerate(g) if t not in (i,j))+sum(t in (i,j) for t in half)
          val+=W-b
          extra+=max(0,N-1-(K+3-W)-b)
        val-=(extra+1)//2
        if val>best[0]:best=val,(g,h,z,sel)
 return best
shapes=[
 ('matching',[(0,1),(2,3),(4,5)]),
 ('path_plus_edge',[(0,1),(1,2),(3,4)]),
 ('star',[(0,1),(0,2),(0,3)])]
for M in (35,39):
    assert 32<M and 31<M-3 and 8+0.5+4+1<M/2
for L,B,K in [(32,488,14),(36,684,18)]:
    assert 95+10+6*(L-21)+comb(L-20,2)<(B+20)//2
    max_by_shape={}
    for name,E in shapes:
        d=[6-sum(i in f for f in E) for i in range(7)]
        H=[()]+[(i,) for i in range(7)]
        max_by_shape[name]=max(test(18,d,E,h,L,K)[0] for h in H)
    top=max(max_by_shape.values())
    assert top=={32:241,36:313}[L] and top<(B+18)//2
    print(f"{L=} {max_by_shape=} upper={top} required={(B+18)//2}")
