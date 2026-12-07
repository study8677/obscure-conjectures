"""Replay all cycle-shape screens and arithmetic of the global budgets."""
from itertools import combinations, permutations
from math import comb

def cycle(C):
    return frozenset(tuple(sorted((C[i],C[(i+1)%len(C)]))) for i in range(len(C)))

def shapes(t):
    ans={cycle(tuple(range(t)))}
    for a in range(3,t//2+1):
        b=t-a
        F=cycle(tuple(range(a)))
        for X in combinations(range(9),b):
            for tail in permutations(X[1:]):
                if tail[0]>tail[-1]:
                    continue
                G=cycle((X[0],)+tail)
                if not F&G:
                    ans.add(F|G)
    return ans

E=set(combinations(range(9),2))
for t,Nshapes in [(6,66),(8,1188)]:
    masks=shapes(t)
    assert len(masks)==Nshapes
    for L,B in [(32,488),(36,684)]:
        gaps=[-999,-999]
        for miss in masks:
            assert sum(set(combinations(J,2))<=miss for J in combinations(range(9),3))<=2
            assert not any(set(combinations(J,2))<=miss for J in combinations(range(9),4))
            G=E-miss
            assert min(sum(i in pair for pair in G) for i in range(9))>=4
            for J in [()]+[(i,) for i in range(9)]:
                F=[p for p in G if not any(i in p for i in J)]
                e=len(F);N=L-e
                deg=[sum(i in p for p in F) for i in range(9)]
                HH=sum(comb(d,2) for d in deg)
                if not J:
                    mixed=N*21
                else:
                    scores=[deg[i]+deg[j] for i,j in miss if i not in J and j not in J]
                    mixed=sum(sorted(scores+[max(deg)]*N,reverse=True)[:N])
                gap=HH+mixed+comb(N,2)-(B+e)//2
                gaps[len(J)]=max(gaps[len(J)],gap)
        assert max(gaps)<0
        print(f"missing={t} {L=} {Nshapes=} triangle_upper_minus_required={gaps}")
assert 2*(72+90)+7*2+8 < 9*39
assert 2*(72+75)+7*2+8-2 < 9*35
assert 2*(72+80)+8 < 9*35
assert 2*(72+64)+7*2+8 < 9*35
assert 2*(72+54)+7*3+8 < 9*35
print("ordinary-coordinate budget gaps verified")
