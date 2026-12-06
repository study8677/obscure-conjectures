from itertools import combinations_with_replacement
from pathlib import Path
from system import system
import json
first=[q for count in range(1,7)for q in combinations_with_replacement(range(1,13),count)if sum(q)==12]
second=[(4,),(1,3),(2,2),(1,1,2),(1,1,1,1)]
def prove(phase,keys,expected):
    seen=[]
    sources=sorted(Path('certificates').glob('first-*.jsonl')) if phase=='first' else [Path('certificates/second.jsonl')]
    for line in (line for f in sources for line in f.read_text().splitlines()):
        ix,q,d=json.loads(line);q=tuple(q)
        assert type(ix) is int and 0<=ix<len(keys) and ix not in seen and keys[ix]==q
        if phase=='first':
            J=(12,)+q
            L=tuple((1+(2<<i),x)for i,x in enumerate(q))
            centers=1
        else:
            J=(12,16)+q
            L=((3,12),)+tuple((2+(4<<i),x)for i,x in enumerate(q))
            centers=2
        A,b,R,M=system(J,L,centers)
        assert len({i for i,y in d})==len(d)
        assert all(type(i) is int and type(y) is int and 0<=i<len(b) and (i<R or y>=0)for i,y in d)
        val=sum(b[i]*y for i,y in d)
        assert val<0
        assert all(sum(A[i][k]*y for i,y in d)>=0 for k in range(M))
        seen.append(ix)
        print(phase,q,'patterns',M,'dual RHS',val)
    remaining=[q for i,q in enumerate(keys)if i not in seen]
    assert remaining==expected
    print(phase,'shapes',len(keys),'excluded',len(seen),'remaining',remaining)
assert len(first)==58 and first[0]==(12,)
prove('first',first,[(12,)])
prove('second',second,[])
print('No list with degree 12 survives.')
