def eval_box(a,u,v):
    E,e,G,g,L,H=a
    assert len(u)==len(e) and len(v)==len(g) and all(x>=0 for x in v)
    assert all(type(x)is int for x in u+v)
    total=0
    for j,(l,r) in enumerate(zip(L,H)):
        q=sum(x*y[j] for x,y in zip(u,E))+sum(x*y[j] for x,y in zip(v,G))
        total+=q*(l if q>=0 else r)
    return total-sum(x*y for x,y in zip(u,e))-sum(x*y for x,y in zip(v,g))
