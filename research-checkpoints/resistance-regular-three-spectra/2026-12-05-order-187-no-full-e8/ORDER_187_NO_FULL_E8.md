# Order 187: no full E8 high component

The preceding checkpoint reduced a possible full E8 component to size
24, with center c an E8 root. Let C be such a component, let T be the other
142 high vertices, let s_T be the sum of their Gram rows for H=17I-L,
and use the normalized sum w with ||w||²=11 and (w,h_i)=1.
The number of edges from T to low vertices is b>=142. The high rows in
T have total H row sum 17*142-b, since they have no edges to C. Therefore,
with delta=w-c-s_T/16,
```
||delta||² = 9 - 2*142/16 + (17*142-b)/256
           = (174-b)/256 <= 1/8.
```

A low row with nonzero projection r to C has r an E8 root and residual
length 1. If it has k neighbors in T then
`|1-(c,r)-k/16| <= sqrt(1/8)`; this follows by taking its dot product
with delta, which is orthogonal to the C span. The integer (c,r) is 0
or 1, since k<=14 makes the displayed inequality impossible for any
other integer. If (c,r)=0, then k>=11. Normalize c=(1/2,...,1/2). A root
orthogonal to c is an integral difference e_i-e_j or a half-sign root
with four signs of each kind. Either has nonzero dot of magnitude one
on exactly 12 pair indices out of the 28 in the E8 root slice, irrespective
of the chosen orientation. At most four indices are missing, so a
compatible such root has at least eight neighbors in C. Together with
k>=11 this contradicts degree 14. Thus each nonzero r has (c,r)=1
and is one of the eight roots belonging to the four missing pairs.
There are exactly ten low rows with nonzero r: taking the dot of c
with the sum of all rows gives 17||c||²=34, of which 24 comes from C.

Each of these eight possible roots has multiplicity at most two. If
r occurs twice, their residual unit vectors are antipodes: the full
off-diagonal entry is 0 or 1, whereas the r contribution is 2.
The two copies are therefore adjacent to one another (full dot 1).
They cannot see T or any zero-projection low rows, as the relevant
pair of dots would be t and -t, both in {0,1}. No low with projection
c-r (the partner root, with dot -1 to r) can occur either. For any
other nonzero projection distinct from r and c-r, its root dot with r
is 0 or 1. Its residual pairing with the antipodal pair must be zero,
as both full dots lie in {0,1}. Thus a doubled root's vertex degree
is exactly one plus the number of its neighbors in C plus the sum
of multiplicities of the other projected roots with dot one to it.
This exact total must equal 14.

For completeness of the finite enumeration, the selected 24 pair
indices form a simple graph on eight coordinates obtained by removing
four edges from K8. The triangular-graph induced degrees at index
{u,v} have parity d_u+d_v modulo two. Since the selected order 24 is
even, switching flips all degree parities together or flips none, so
their parity must be uniform. The coordinate graph is connected
(removing four edges cannot disconnect K8) and not bipartite
(it has 24 edges, greater than 16), hence every selected coordinate
edge has even endpoint sum and all eight coordinate degrees have
the same parity. The removal graph therefore has all degrees even
or all odd. With four edges it is respectively a 4-cycle or a perfect
matching. Permuting coordinates normalizes each to the supplied
representative. A simultaneous reversal of all orientations
is an E8 isometry, so one selected index can be fixed unswitched.

The switch enumeration leaves 5,760 orientations with internal degree
in {10,12,14}. The exact integer checker tests all projection
multiplicities up to two by a two-plus-two meet in the middle. It
requires ten total occurrences, the exact low-neighbor count at
every selected high row, absence of a partner of a doubled root,
and the exact doubled-row degree formula above. No orientation
admits such multiplicities. Thus size 24 is also excluded.
The surviving order-187 spectrum remains open through ordinary line
graphs and exceptional components of type E6 or E7.
