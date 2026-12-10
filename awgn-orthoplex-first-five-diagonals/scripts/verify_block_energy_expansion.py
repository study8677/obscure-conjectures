#!/usr/bin/env python3
"""Exact checks for expanding selected unordered block pairs to the ordered energy."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from verify_augmented_lift import dot, linear


def verify():
    rng=Random(241337)
    count=0
    for r in range(3,11):
        for trial in range(10):
            k=r-1
            sizes=[rng.randint(2,5) for _ in range(r)]
            ids=list(range(sum(sizes)))
            rng.shuffle(ids)
            blocks=[]
            offset=0
            for n in sizes:
                blocks.append(ids[offset:offset+n])
                offset+=n
            probs=[]
            for n in sizes:
                raw=[Q(rng.randint(1,7)) for _ in range(n)]
                probs.append([v/sum(raw) for v in raw])
            values=[Q(rng.choice((-3,-3,-1,0,1,3,3)),5) for _ in blocks]
            pos=[i for i,x in enumerate(values) if x>=0]
            neg=[i for i,x in enumerate(values) if x<0]
            if pos and neg:
                p=max(pos,key=values.__getitem__)
                q=min(neg,key=values.__getitem__)
                chosen=list(combinations(pos,2))+list(combinations(neg,2))
                chosen+=list(product([i for i in pos if i!=p],[i for i in neg if i!=q]))
            else:
                chosen=list(combinations(range(1,r),2))
            orient=chosen+[(j,i) for i,j in chosen]
            assert len(orient)==k*(k-1) and len(set(orient))==len(orient)
            raw=[[Q(rng.randint(-10,10),25) for _ in range(4)] for _ in ids]
            projected=[[0]+p[1:] for p in raw]
            s=Q(2+trial)
            terms=[(i,j,w*v) for a,b in orient
                   for i,w in zip(blocks[a],probs[a],strict=True)
                   for j,v in zip(blocks[b],probs[b],strict=True)]
            assert all(i!=j for i,j,_ in terms)
            assert len({(i,j) for i,j,_ in terms})==len(terms)
            assert sum(w for _,_,w in terms)==k*(k-1)
            cent=[linear([projected[i] for i in g],w) for g,w in zip(blocks,probs,strict=True)]
            pScore=sum(w*s*dot(projected[i],projected[j]) for i,j,w in terms)
            assert pScore==2*sum(s*dot(cent[a],cent[b]) for a,b in chosen)
            xScore=sum(w*s*dot(raw[i],raw[j]) for i,j,w in terms)
            err=max(Q(),*(s*(dot(projected[i],projected[j])-dot(raw[i],raw[j])) for i,j,_ in terms))
            assert xScore>=pScore-err*sum(w for _,_,w in terms)
            val=lambda i,j:max(Q(),1+s*dot(raw[i],raw[j]))
            energy=sum(val(i,j) for i in ids for j in ids if i!=j)
            selected=sum(val(i,j) for i,j,_ in terms)
            assert selected<=energy
            assert sum(w for _,_,w in terms)+xScore<=max(w for _,_,w in terms)*selected
            count+=1
    print(f"PASS {count} exact block-to-ordered-site energy fixtures")


if __name__=='__main__':
    verify()
