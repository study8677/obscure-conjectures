from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json,sys
base=Path(__file__).resolve().parents[1]/'certificates'
checked={}
for t in range(5,18):
    n=56-2*t
    assert all(s-F(s*s,n)>3 for s in range(4,n-3))
    assert all(s-F((s-2)**2,n)>3 for s in (n-3,n-2))
    assert 2+F(52,17)>3
    types=0; lminmax=0
    for a,b,c in product(range(t+1),repeat=3):
      d=t-a-b-c
      if d<0:continue
      vec=(a,b,c,d)
      if sum(x>0 for x in vec)<2 or any(t-x>13 for x in vec):continue
      assert all(t-x>0 for x in vec)
      leaves=[13-t+x for x in vec];lminmax=max(lminmax,min(leaves))
      types+=1
    if n<=24:assert lminmax<=1
    if n>=26:
      cats=[(1,2*n+1),(0,n),(-1,1),(2,n+4),(1,1),(3,9)]
      for i in (2,4,5):
        for j in range(6):
          b,d=cats[i];c,e=cats[j]
          assert n-b*c>0 and (n-b*c)**2>d*e
      assert F(n+4,n-12)<3
      assert F(2*(n+4),n-5)<3
      assert F(2*n+1,n-12)<4
    checked[str(t)]={'gauge_denominator':n,'labeled_multiplicity_vectors':types,'maximum_minimum_leaf_count':lminmax}
assert 576-12-2*24-30-14*24==150
assert 9*8+2*7+3*10<150
assert 13*8+3*10<150
assert 9*8+6*7+3*10<150
R=json.loads((base/'roster-input.json').read_text())
assert len(R)==13 and all(len(r)==3 and sum(c[0]=='A' and c[1]==[14] for c in r)==2 for r in R)
assert sorted(c[3] for r in R for c in r if c[0]=='O' and c[1]==[13]*4)==list(range(5,18))
out={'gauge_checks':checked,'four_host_rows_excluded':13,'surviving_H80_ordinary_rows':0}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert out==json.loads((base/'certificate.json').read_text())
