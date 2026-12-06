from pathlib import Path
from fractions import Fraction as F
import json,sys
from roster import res,cnt
from marks import model
base=Path(__file__).resolve().parents[1]/'certificates'
L=list(map(json.loads,(base/'witnesses.jsonl').read_text().splitlines()))
W={tuple(r):w for r,w in L}
assert len(W)==len(L)==45 and set(W)<=set(res)
for r,w in W.items():
    A,B,E,N=model(*r)
    if not N:
        assert not w
        continue
    assert len(dict(w))==len(w)
    assert all(type(i) is int and type(v) is int and 0<=i<len(B) and (i<E or v>=0) for i,v in w)
    assert sum(v*B[i] for i,v in w)<0
    assert all(sum(v*A[i][j] for i,v in w)>=0 for j in range(N))
u=[r for r in res if r not in W]
assert len(res)==69 and len(u)==24
assert {r for r in u if r[1]>=27}=={(2,28,0,0,0,12),(3,27,0,0,0,12),(1,27,0,0,0,14)}
h,d,n,H,a,b,c=40,39,315,151,3,35,42
assert c*H*(n-H)//n==3301 and 3301//H==21
p=lambda x:x*x+x-(b+c)*x+b*c-F(b*c,n)
assert (p(d),p(h))==(F(67,3),F(76,3))
assert 30+b+c-d-h-F(b*c,n)==F(70,3)
for J,A,need in [(28,2,134),(27,3,172),(27,1,132)]:
    k=42-J-A
    got=(h-a)*p(h)-(J-1)*(J-F(29,3))-(F(70,3)+2)*k-(A-1)*(A-2+k-F(23,3))
    assert got==need
for J in (27,28):
    s=J+1;r=J-2
    assert [i for i in range(J+1)if i-F(i*i,s)<=3]==[0,1,2,3,r,r+1,r+2]
    diag=lambda q:s*(3-q)+q*q
    for q in (r,r+1,r+2):
        opt=[(o,e,s*e-s*o+r*q)for o in range(r+q-J,min(r,q)+1)for e in (0,1)if (s*e-s*o+r*q)**2<=diag(r)*diag(q)]
        assert opt==[(r+q-J,1,9-3*(q-r))]
    if J==27:
        for q in (1,2,3):
            assert {(o,e)for o in range(q+1)for e in (0,1)if (s*e-s*o+r*q)**2<=diag(r)*diag(q)}=={(q,0)}
assert 2*F(2*27**2,60)-33>4
assert 2*F(2*26**2,58)-32>4 and F(2*26**2,30)>32
assert 4*57-12*27<0 and 29*60<54**2 and F(59,3)*29<27**2
assert 4+F(28,4)<F(576,116)+7 and 4+F(28,3)<F(576,60)+F(784,168)
assert 6*4+3*32==120 and 6*(-24)+3*4==-132
assert 5*25<134 and 5*24<132
out={'coarse_screen':dict(sorted(cnt.items())),'local_dual_exclusions':45,
     'after_local_duals':u,'after_large_clique_exclusions':[r for r in u if r[1]<=26],
     'global_host_cap':26}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert json.loads(json.dumps(out))==json.loads((base/'certificate.json').read_text())
