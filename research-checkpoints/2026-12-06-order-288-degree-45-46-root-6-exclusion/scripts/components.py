from itertools import combinations_with_replacement,permutations
from functools import lru_cache
import ast
from pathlib import Path

def allowed():
    line=next(x for x in Path('certificates/modes.txt').read_text().splitlines() if x.startswith('(288, 45, 46,') and 'bipartite only 1 ' in x)
    return {(A,B)for k,A,B,t in ast.literal_eval(line[line.index(' modes [')+7:])}
def census(S):
    degrees=sorted({j for _,j in S})
    for u in range(1,5):
        for J in combinations_with_replacement(degrees,u):
            if sum(J)!=48:continue
            masks=[(m,[i for i in range(u) if m>>i&1]) for m in sorted(range(1,1<<u),key=lambda m:(-m.bit_count(),m))
                   if all((m.bit_count(),J[i])in S for i in range(u)if m>>i&1)]
            @lru_cache(None)
            def rec(t,rem):
                if t==len(masks):return ((),) if not any(rem) else ()
                m,I=masks[t]
                if any(rem[i] and not any(i in U for _,U in masks[t:]) for i in range(u)):return ()
                if len(I)==1:xvals=[rem[I[0]]]
                else:xvals=range(min(rem[i]for i in I)+1)
                R=[]
                for x in xvals:
                    L=tuple(y-x if i in I else y for i,y in enumerate(rem))
                    R.extend((((m,x),)+r if x else r)for r in rec(t+1,L))
                return tuple(R)
            for row in rec(0,J):
                yield J,row

@lru_cache(None)
def canon(J,items):
    u=len(J)
    def move(p):
        h=tuple(J[j]for j in p)
        if h!=tuple(sorted(J)):return None
        S=tuple(sorted((sum(1<<i for i,j in enumerate(p)if m>>j&1),k)for m,k in items))
        return h,S
    return min(q for p in permutations(range(u))if(q:=move(p))is not None)
def split(J,S):
    u=len(J);v=0
    while v!=(1<<u)-1:
        w=1<<next(i for i in range(u)if not v>>i&1)
        while True:
            z=w
            for m,_ in S:
                if w&m:z|=m
            if z==w:break
            w=z
        v|=w
        l=[i for i in range(u)if w>>i&1]
        yield canon(tuple(J[i]for i in l),tuple((sum(1<<j for j,i in enumerate(l)if m>>i&1),x)for m,x in S if m&w))
