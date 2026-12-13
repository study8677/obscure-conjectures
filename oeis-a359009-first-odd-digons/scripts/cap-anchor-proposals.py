"""Choose an interior axial point for a star-shaped cap proof."""
import json,sys
from pathlib import Path
S=2**48
a=json.loads(Path(sys.argv[1]).read_text())
N=a['N'];H=a['h0'];r=a['r'];R=a['R'];lo,hi=a['x']
def lower(A,B):return min(x*y for x in A for y in B)//S
def upper(A,B):return -((-max(x*y for x in A for y in B))//S)
def score(k):
    l=lower((N[0]+k,N[1]+k),(N[0]+H,N[1]+H))-upper(N,R)
    w=lower(N,r)-upper((k,k),(k,k))
    return l,w
k=(lo+hi)//2
L,U=score(k)
if min(L,U)<=0:
    raise ValueError((k,L,U))
print(k,L,U)
