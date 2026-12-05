from math import ceil
from pathlib import Path
from sys import argv
import json
from fractions import Fraction as F
def calc():
    assert min(a*(16-a) for a in range(2,15))==28
    assert [a for a in range(2,15) if a*(16-a)<=40]==[2,3,13,14]
    assert min(13*x+13*y-x*y for x in (2,3) for y in (2,3))==48
    assert ceil(224/15)==15
    assert 224+2*15>240
    assert ceil((39*8)/13)==24
    assert 6*39+2*24>240
    assert F(4)-F(16,16)==3
    assert 28*8==224
    assert 4*(8-1)-27==1
    assert 8+1<21
    assert ceil(224/6)==38
    assert 6*28+2*38==244>240
    assert 13+13+14==40 and 40%3!=0
    return dict(cutoff='1',conditional_cutoff='61/60',extreme_sizes_if_single=[28,39],
                two_sign_lower=254,one_sign_39_lower=282,one_sign_28_lower_without_k4=244)
if __name__=='__main__':
    c=calc()
    if argv[1:]==['--emit']:print(json.dumps(c,separators=(',',':')))
    else:
        assert c==json.loads((Path(__file__).parent.parent/'certificates/bounds.json').read_text())
        print('Exact inequalities for the squared-norm cutoff 1.')
