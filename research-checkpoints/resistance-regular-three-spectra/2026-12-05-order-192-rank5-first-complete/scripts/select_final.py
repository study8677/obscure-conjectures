from sys import stdin,argv
from itertools import zip_longest
seen=first=kept=0
with open(argv[1]) as short, open(argv[2]) as cond:
    for i,(line,s) in enumerate(zip_longest(stdin,short)):
        assert line is not None and s is not None
        j,result=s.split()
        assert int(j)==i and result in ('KEEP','CLOSED')
        seen+=1
        if result=='KEEP':
            j,result=next(cond).split()
            assert int(j)==first and result in ('KEEP','CLOSED')
            first+=1
            if result=='KEEP':
                print(f'{i}\t{line}',end='')
                kept+=1
    assert next(cond,None) is None
assert (seen,first,kept)==(695410,61820,14675)
