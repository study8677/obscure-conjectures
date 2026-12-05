from itertools import combinations
from math import comb
from pathlib import Path
from sys import argv
import json

def replay():
    vs=[tuple(1 if i in k else -1 for i in range(11))
        for k in combinations(range(11),9)]
    distinct = set()
    for i,u in enumerate(vs):
        nu={k for k,x in enumerate(u) if x<0}
        for v in vs[i+1:]:
            nv={k for k,x in enumerate(v) if x<0}
            # 4 times the projection inner product.
            m=sum(x*y for x,y in zip(u,v))
            distinct.add((len(nu&nv),m))
            if nu&nv:assert m-1>4
    # Residual squared norm 1/4. The w-residual inner product,
    # multiplied by four, is 15-2P. For P=9 this is -3.
    Pmax=max(p for p in range(12) if (15-2*p)**2<=13)
    assert Pmax==9
    coexisting=[p for p in range(12) if abs(15-2*p)==3]
    assert coexisting==[6,9]
    high=2*comb(9,2)+9
    max9=9//2
    total=[high+12*12+comb(12,2),high+max9*14+(12-max9)*11+comb(12,2)]
    assert high==81 and total==[291,291] and max(total)<296
    large_max=max(comb(a-1,2)+comb(b-1,2)+g+comb(14,2)
                  +(16-a)*(a-1+min(2,b-1-g))+(16-b)*(b-1+min(2,a-1-g))
                  for a in range(9,17) for b in [18-a] for g in range(b))
    assert large_max==293 and large_max<295
    return dict(large_nonbipartite_l14_upper=large_max,dot_classes=sorted(map(list,distinct)),coexisting_plus_counts=coexisting,
                max_P9=max9,upper_bounds=total,target=296)
if __name__=='__main__':
    c=replay()
    if argv[1:]==['--emit']:print(json.dumps(c,separators=(',',':')))
    else:
        assert c==json.loads((Path(__file__).parent.parent/'certificates/cap.json').read_text())
        print('Last 11-vertex nonbipartite case: at most 291 triangles, needs 296.')
