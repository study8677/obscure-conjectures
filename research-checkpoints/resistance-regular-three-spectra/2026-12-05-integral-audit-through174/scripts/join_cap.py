"""Verify local ledger numbering and renumber three contiguous stages."""
from pathlib import Path
import sys
band,*lens=sys.argv[1:]
offset=0
assert len(lens)==3
for path,size in zip([f'gram165/full_{band}.cap',f'gram165/second/{band}.cap',
                      f'gram165/final/{band}.cap'],map(int,lens)):
    n=0
    with Path(path).open() as f:
        for line in f:
            i,data=line.split(' ',1)
            assert int(i)==n
            print(offset+n,data,end='')
            n+=1
    assert n==size
    offset+=n
