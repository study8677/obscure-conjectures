import sys
for l in sys.stdin:
    assert not l.startswith('GRAPH '),l
    print(l.strip())
