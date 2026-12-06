n,l,h,a,b,c,H=324,68,69,12,54,72,210
V=b*c//n
p,q=[d*d+(1-b-c)*d+b*c-V for d in (l,h)]
assert (b*c)%n==0 and (V,p,q)==(12,0,12)
assert H%2==0 and q==V
K=H//2
sol=[(o,j,h-o-j) for o in range(h+1) for j in range(h+1-o) if 2*o+j==a]
assert sol and max(o for o,j,s in sol)<K
assert 2*(1+min(s for o,j,s in sol))>K
assert [j for o,j,s in sol if o==0]==[12]
print('rank-one diagonals:',p,q,'each high sign class:',K)
print('opposite-high cap:',max(o for o,j,s in sol),'same-sign degree floor:',min(s for o,j,s in sol))
print('without opposite-high edges, low-neighbor count must be',12)
print('order-324 degree-68/69 spectrum excluded')
