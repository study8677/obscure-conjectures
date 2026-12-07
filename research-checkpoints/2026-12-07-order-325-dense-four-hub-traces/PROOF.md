# Further side-sector bounds for small dense odd bipartite bases

Consider connected ordinary simple bipartite bases with all site
degrees odd, as components in the two order-325 rows. We treat a
3-by-13 base with 25 edges, and 4-by-12 bases with 30 or 34 edges.
These are component bounds, not whole spectrum exclusions.

The 3-by-13 base has 14 missing edges. Each leaf has either zero
or two omissions. As in the [three-hub checkpoint](../2026-12-07-order-325-dense-three-hub-traces/PROOF.md),
the three counts of degree-one leaves by their omitted hub pairs
have equal parity. They sum to seven, so, up to hub permutation,
they are (5,1,1) or (3,3,1).

In a 4-by-12 base each leaf misses either one or three hubs. With
30 or 34 edges there are respectively three or one triple omissions;
the remaining leaves each omit one hub. For hub i encode the number
of triple-omission leaves that keep hub i as tᵢ, and the number
of singleton omissions at i as sᵢ. Each hub has odd omitted degree
because 12 is even and its degree is odd. Thus sᵢ+T−tᵢ is odd,
where T=Σtᵢ. Conversely these counts determine the base up to leaf
permutation; sorting the pairs (tᵢ,sᵢ) also quotients hub permutation.
Enumerate the two sums and parity equations exactly, then discard
profiles whose high-induced degree falls below six on any edge.
Seventeen 30-edge profiles and nine 34-edge profiles remain.

The script replays the [spanning-tree projection and deficit method](../2026-12-07-order-325-dense-three-hub-traces/PROOF.md).
For each omission profile, enumerate all low projections of norm
squared q≤3 that have bit pairings with the ordinary high roots.
Discard those failing the outside charge inequality or short-residual
parity condition. Use the comparison q≥αw+βv−d for the sum of hub
coordinates w, squared projection v in the zero-sum leaf sector,
and positive deficit d. For the 3-by-13 base use (α,β)=(15/13,137/176);
for both 4-by-12 sizes use (5/4,21/32). As in the cited method, bound
each deficit projection's multiplicity by the squared norm of its
residual sum and by the common high-neighbor cutoff. The Python
checker calculates these rational deficits directly for every
admissible profile and both rows; no optimization solver is needed
to replay the results. Combine the deficit bounds with the hub
coordinate sum, the minimum-nine leaf sector, and the compressed
trace identity. Taking the weakest bound for each size gives:

| (a,b,m) | 32/33 | 36/37 |
|---|---:|---:|
| (3,13,25) | 494737/240240 | 599699/286000 |
| (4,12,30) | 5949/2240 | 21879/8000 |
| (4,12,34) | 18157/6720 | 22069/8000 |
