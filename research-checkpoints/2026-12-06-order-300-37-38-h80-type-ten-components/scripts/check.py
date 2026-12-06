from pathlib import Path
from collections import Counter
import json,sys
Q=Path(sys.argv[1])
R=list(map(json.loads,(Q/'input.jsonl').read_text().splitlines()))
assert len(R)==25
types=set()
for a,b,p,q,c,k in R:
    if 8 in (a,b) or 10 in (a,b):
        assert a in {8,10} and b in {8,10} and p==q==0
        assert c==a+b-12
        types.add((a,b))
assert types=={(8,8),(8,10),(10,10)}
assert [n for n in range(12,21) if 4*n+1<=80 and
        10*(n-12)<=(n-11)*(n-10)]==[12,19]
assert 80-(4*19+1)==3<13
assert 80-4*19==4
assert 8*9-10*7==2
assert 2*7>8
# The sets of neighbors of the 4 degree-eight complement vertices:
# star: 7 common neighbors, 4 extra, 4 outside; top: 5 common, 4 omitted, 6 outside.
assert 15-(7+4)==4 and 15-9==6
assert 7*(10-4-4)>4
assert 4*(10-3-6)==4 and 9>7
# At n=12, complement parts of size two or four.
counts=[[x,12-x,48+x,80-(48+x)] for x in range(2,13,2) if (12-x)%4==0]
assert counts==[[4,8,52,28],[8,4,56,24],[12,0,60,20]]
all_sizes = {
 'smallest_another_high_component': 13, 'all_attached':[14,16],
 'ordinary_bipartite_odd_single_host':[13,15,17],
 'ordinary_bipartite_odd_multiple_host_min':26,
 'ordinary_even_weight_two_port_min':24,
 'ordinary_weights_eight_and_ten_min':48,
 'ordinary_weight_nine':54
}
block=Counter()
for a,b,p,q,c,k in R:
    block['eight-ten' if {a,b} <= {8,10} else
          'nine' if {a,b}=={9} else
          'even-small-port' if a==2 and b in {12,14,16} else
          'odd-small-port' if a in {1,3} and b in {13,15,17} else
          'invalid']+=1
assert not block['invalid']
d={'mixed_component_sizes':[52,56], 'n19_exclusions':['star','top'],
   'other_component_size_rules':all_sizes,'roster_blocks':dict(block)}
print(json.dumps(d,indent=2,sort_keys=True))
if len(sys.argv)>2: assert d==json.loads((Q/'bounds.json').read_text())
