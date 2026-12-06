from collections import Counter
import cut_lattice_edges_filter as t
assert t.C==1958
Zmax=t.zmax
A=((14,60),(16,11),(18,39),(20,12))
E0=sum(n*(k-16)*(k-18)for k,n in A)
assert E0==576 and sum(n for k,n in A)==t.H and sum(k*n for k,n in A)==t.C
t.zmax=Zmax-7*E0
ct=Counter();lattice=Counter();edge=Counter()
for E,B in t.counts(range(1,26,2),t.L,11,13):
    h=max(k for k,n in B)
    z=t.zmax-7*E;ct[h]+=1
    uh=(-z-t.H)//7;ul=(z-t.L)//7
    assert 7*uh==-z-t.H and 7*ul==z-t.L and (uh-t.H)%2==0 and (ul-t.L)%2==0
    x=t.score(t.make_intervals(A,B,True),(uh-t.H)//2)
    y=t.score(t.make_intervals(B,A,False),(ul-t.L)//2)
    if x is None or y is None or x+y>882*z:continue
    lattice[h]+=1
    need,capacity=t.edge_test(A,B,E+E0)
    if need>capacity:continue
    edge[h]+=1
    print((A,B,x+y-882*z,(need,capacity)))
print('raw:',sorted(ct.items()))
print('lattice:',sorted(lattice.items()))
print('edge:',sorted(edge.items()))
