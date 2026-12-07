from itertools import combinations_with_replacement

def minimum(t):
    if t==5:
        return 5
    if t<=6:
        return 7
    return t+int(t%2==0)

def actual_profiles(b,h):
    if (h-b)%2 or h<b:
        return []
    t=(h-b)//2
    # With zero shared leaves, the three hubs are in distinct components.
    if not 1<=t<=b:
        return []
    out=[]
    for d in combinations_with_replacement(range(1,14,2),3):
        if sum(d)!=h or min(d)<t:
            continue
        # Construct the edges for all full leaves and all three private blocks.
        edges={(i,j) for i in range(3) for j in range(t)}
        start=t
        for i,di in enumerate(d):
            edges.update((i,j) for j in range(start,start+di-t))
            start+=di-t
        assert start==b and len(edges)==h
        left=[sum(k==i for k,j in edges) for i in range(3)]
        right=[sum(k==j for i,k in edges) for j in range(b)]
        assert left==list(d) and all(x%2 for x in left+right)
        if any(left[i]+right[j]-2<6 for i,j in edges):
            continue
        out.append(d)
    return out

ok=[]
for b in range(3,85):
    for h in range(b,85):
        t=(h-b)//2
        claim=(h-b)%2==0 and 1<=t<=13 and h%2==1 and 3*minimum(t)<=h<=39
        got=actual_profiles(b,h)
        assert bool(got)==claim,(b,h,got,claim)
        if got:
            ok.append((b,h,t,len(got)))
for b,h in [(7,15),(11,19),(13,19)]:
    assert not actual_profiles(b,h)
print('admissible local sizes',len(ok),'hub profiles',sum(q for _,_,_,q in ok))
for t in range(1,14):
    vals=[h for _,h,z,_ in ok if t==z]
    assert sorted(vals)==list(range(3*minimum(t),40,2))
    print(t, min(vals), max(vals),len(vals))
