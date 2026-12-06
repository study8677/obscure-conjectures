from fractions import Fraction as F
from pathlib import Path
import json,sys
record={}
for J in (18,19):
    r=J-2
    def G(a,b,o): return o-F(a*b,J+1)
    def R(a): return 3-G(a,a,a)
    assert [s for s in range(4,J+1) if R(s)>=0]==list(range(r,J+1))
    o=2*r-J
    q=G(r,r,o)
    assert q>R(r) and q+1-R(r)>1 and 1-q==R(r)>0
    sparse=[(s,d) for s in range(r+1,J+1) for t in range(s+r-J,min(16,r,s)+1)
            if (d:=G(r,s,t))**2<=R(r)*R(s)]
    projected=[]
    for s,d in sparse:
        for t,e in sparse:
            lower=G(s,t,s+t-J)+d*e/R(r)-1
            prod=(R(s)-d*d/R(r))*(R(t)-e*e/R(r))
            assert lower>0 and lower*lower>prod>=0
            projected.append([s,t,str(lower),str(prod)])
    h=20-o+3
    margins=[]
    for k in range(12,27,2):
        A=40-J-k
        if A<1: continue
        margin=576-(J-1)*(J-12)-(30-J)*(A-1)-16*k-h*(J-3)
        assert margin>0
        margins.append([A,k,margin])
    if J==19:
        assert 2*(J-1)-J>16 and 20-(2*(J-1)-J)+2+1<=h
    record[str(J)]={'first_heavy_mask':r,'sparse':[[s,str(d)] for s,d in sparse],
                    'sparse_pair_tests':projected,'heavy_bound_if_two_first_masks':h,
                    'contradiction_margins':margins}
print(json.dumps(record,sort_keys=True,indent=2))
if len(sys.argv)>1: assert json.loads(Path(sys.argv[1]).read_text())==record
