"""Exact arithmetic in the Frobenius rank comparison."""
from fractions import Fraction
import json
from pathlib import Path
from sys import argv
def calc():
    n0=13
    data=[]
    for name,Z,B,w2,r,dmin,c in [('21/22',24,12,8,5,4,Fraction(1,2)),
                                  ('29/30',32,20,6,4,7,Fraction(1,1))]:
        assert c==(Z-8)*Fraction(1,4)/w2
        scale=2 if name=='21/22' else 1
        diag=scale*(Z//2-8-c)
        assert diag==7
        off=[scale*(v-c) for v in (0,1,2)]
        e=scale*(1-c)
        pair_sq=max(v*v for v in off)
        # tr(M^2)/n <= slope*n + intercept.
        slope=pair_sq
        intercept=diag*diag-pair_sq-dmin*(pair_sq-e*e)
        # Required 49*n <= r*(slope*n+intercept), impossible from n0.
        gain=diag*diag-r*slope
        assert gain>0 and gain*n0>r*intercept
        assert B in (12,20)
        data.append(dict(case=name,base_order_at_least=n0,rank_at_most=r,diagonal=int(diag),
                         off_diagonal=list(map(int,off)),edge_entry=int(e),
                         trace_square_upper_per_vertex=[int(slope),int(intercept)],
                         positive_difference_at_13=int(gain*n0-r*intercept)))
    return data
if __name__=='__main__':
    c=calc()
    if argv[1:]==['--emit']:print(json.dumps(c,separators=(',',':')))
    else:
        assert c==json.loads((Path(__file__).parent.parent/'certificates/rank-bounds.json').read_text())
        print('Exact rank comparison excludes every ordinary nonbipartite base of order >=13 in the stated spectra.')
