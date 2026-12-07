from itertools import combinations
from math import comb
def masks(n=8,k=3):
    return sorted(sum(1<<i for i in a)for a in combinations(range(n),k))
def maximum():
    X=masks()
    V=[(x,s)for x in X for s in (1,-1)]
    def ok(a,b):
        x,s=a;y,t=b
        n=(x&y).bit_count()
        return (n in (0,1)) if s==t else (n in (1,2))
    adj=[sum(1<<j for j,w in enumerate(V) if ok(p,w))for p in V]
    anchor=V.index((7,1))
    incumbent=0;nodes=0;best=[]
    def visit(seq,cands):
        nonlocal incumbent,nodes,best
        nodes+=1
        if len(seq)>incumbent:incumbent=len(seq);best=seq
        while len(seq)+cands.bit_count()>incumbent:
            v=cands&-cands;cands^=v
            j=v.bit_length()-1
            visit([*seq,j],cands&adj[j])
    visit([anchor],adj[anchor])
    return incumbent,nodes,[V[j]for j in best]
if __name__=='__main__':print(maximum())
