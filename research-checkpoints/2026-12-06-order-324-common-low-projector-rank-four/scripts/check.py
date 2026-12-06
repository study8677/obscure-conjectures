from rank_three import model as m3,optimum
from rank_three_compat import lattice
from equal_lows import model as m4
from neighborhood import build
from helpers import eval_box
from pathlib import Path
from collections import Counter
import gzip,json
root=Path(__file__).resolve().parents[1]/'certificates'
def dot(a,b):return sum(x*y for x,y in zip(a,b))
# Verify the upper bounds on the four high classes from the
# longitudinal count, sum and square-sum constraints.
N=152;sol=[]
for a in range(N+1):
    for b in range(N+1-a):
        for c in range(N+1-a-b):
            d=N-a-b-c
            q=(a,b,c,d)
            if dot(q,(-14,-5,4,13))==-688 and dot(q,(196,25,16,169))==10856:
                sol.append(q)
assert len(sol)==18 and tuple(map(max,zip(*sol)))==(44,107,52,17)
print('four high classes: 18 exact longitudinal count patterns')
B=json.loads((root/'equal_lows.json').read_text());used=set();cnt=Counter()
for ty,p,S,E,e,L,U in m4():
    k=str((ty,p));z=B[k];used.add(k)
    if z=='lattice':assert lattice(E,e);cnt['lattice']+=1
    else:
        assert len(z)==len(e) and all(type(s)is int for s in z)
        assert optimum(z,E,e,L,U)>0
        cnt['box']+=1
assert used==set(B) and cnt=={'lattice':772,'box':3}
print('rank four degree 33/34:',sorted(cnt.items()))
A=json.loads(gzip.decompress((root/'rank_three.json.gz').read_bytes()))
T=(324,67,70,6,60,72,3,48,272,258);used=set();cnt=Counter()
for mo in m3(T):
    ty,p,S,E,e,L,U=mo
    k=str((T,ty,p));tag,z=A[k];used.add(k);cnt[tag]+=1
    if tag=='box':
        assert len(z)==len(e) and all(type(s)is int for s in z)
        assert optimum(z,E,e,L,U)>0
    else:
        assert tag=='neighbor'
        j,u,v=z;assert j in (0,1,2)
        assert eval_box(build(T,mo,j),u,v)>0
assert used==set(A) and cnt=={'box':1361,'neighbor':24}
print('rank three degree 67/70:',sorted(cnt.items()))
print('two further order-324 spectra excluded')
