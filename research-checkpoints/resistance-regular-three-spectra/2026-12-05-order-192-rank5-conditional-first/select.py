from sys import stdin,stdout,argv
from itertools import zip_longest
with open(argv[1]) as f:
    count=0
    for i,(t,led) in enumerate(zip_longest(stdin,f)):
        assert t is not None and led is not None
        j,k=led.split();assert int(j)==i and k in ('KEEP','CLOSED')
        if k=='KEEP':stdout.write(t);count+=1
    assert i+1==695410 and count==61820
