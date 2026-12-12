#!/usr/bin/env python3
"""Independent exact checks for deflation and its induced joint marker symmetry."""
from collections import Counter
from itertools import chain
from sys import argv
from compositions import children, grow
from conservation_rows import all_compositions, cuts
from suffix_conservation import labels

def deflate(b):
    return b[:-1]+(1,)*(b[-1]-1) if b else ()

def joint(D):
    C=Counter()
    for b,w in D.items():
        for x,y in cuts(b):C[x,y]+=w
    return C

def swap(J):
    return Counter({(y,x):v for (x,y),v in J.items()})

if __name__=='__main__':
    for b in all_compositions(13):
        if not b:continue
        assert list(map(deflate,children(b)))==list(children(deflate(b)))+[(1,)*len(b)],b
        J=Counter(cuts(deflate(b)))
        for h in range(len(deflate(b))+1):
            J[h,len(deflate(b))-h]-=1
        assert +J==Counter((y-1,x-1) for x,y in labels(b,len(b)-1)),b
    print('8191 nonempty compositions: ordered commutator and exact joint marker identity')
    dep=int(argv[1]) if len(argv)>1 else 8
    for seed in chain((tuple([1]*k) for k in range(8)), ((k,) for k in range(2,9))):
        D=Counter({seed:1})
        for i in range(dep+1):
            Y=Counter()
            for b,w in D.items():Y[deflate(b)]+=w
            J=joint(Y)
            assert J==swap(J), (seed,i)
            if i<dep:D=grow(D)
        print(f'seed={seed} through={dep} {sum(D.values())} histories; deflated joint cut symmetry',flush=True)
