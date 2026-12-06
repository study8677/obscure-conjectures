import cut_lattice_edges_filter as base
from cut_lattice_edges_filter import C,H,L,zmax,counts,score,make_intervals,edge_test
from cut1966_struct import excluded
assert C==1966
for g,q in ((61,7),(62,9)):
    e=8*(g+q)
    base.zmax=zmax-7*e
    a=((14,g),(18,7+g-2*q),(20,q))
    assert sum(n for k,n in a)==H and sum(k*n for k,n in a)==C
    n=l=t=0
    maxh=0
    for eb,b in counts(range(1,26,2),L,11,13):
        z=zmax-7*(e+eb)
        if z<0:continue
        n+=1
        x=score(make_intervals(a,b,True),((-z-H)//7-H)//2)
        y=score(make_intervals(b,a,False),((z-L)//7-L)//2)
        if x is None or y is None or x+y>882*z:continue
        l+=1
        r,s=edge_test(a,b,e+eb)
        if r>s or excluded(a,b):continue
        t+=1
        maxh=max(maxh,max(k for k,_ in b))
    print(q,g,n,l,t,maxh)
