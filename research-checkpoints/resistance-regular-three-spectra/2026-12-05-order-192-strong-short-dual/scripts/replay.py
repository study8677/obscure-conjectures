from fractions import Fraction as F
from pathlib import Path
from sys import argv
import json
def calc():
    degrees=[a for a in range(2,15) if a*(16-a)<=37]
    assert degrees==[2,14]
    assert 14+13*2==40 and 2*28>37
    assert 22-14==8 and 28*8==224
    assert (2*21-4)//3==12 and 14>12
    allowed=[k for k in range(7) if F(k)-F(k*k,16)<=3]
    assert allowed==list(range(5)) and 2*max(allowed)==8
    assert 6*28+2*(224//8)==224
    assert F(224,240)==F(14,15)
    return dict(extreme_class_min=28,max_size_under_short_threshold=37,
                possible_base_degrees=degrees,forced_class_edges=28,
                outside_edges_to_value_one=224,max_neighbors_per_value_one=8,
                second_moment_lower=224,dual_norm_squared_threshold='14/15')
if __name__=='__main__':
    c=calc()
    if argv[1:]==['--emit']:print(json.dumps(c,separators=(',',':')))
    else:
        assert c==json.loads((Path(__file__).parent.parent/'certificates/bounds.json').read_text())
        print('Dual squared norm <14/15 rules out an integral eigenvector entry of magnitude two.')
