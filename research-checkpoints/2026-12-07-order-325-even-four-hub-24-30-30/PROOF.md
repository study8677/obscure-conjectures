# Excluding an even 24+30+30 four-hub packing

For the order-325 degree 36/37 row, consider one ordinary
high component with complete bipartite base K4,6 and two
ordinary components whose bases have sides 4 and 11, 30
edges and all degrees even. These have 24, 30 and 30 high
vertices, respectively. They are a different packing from
the odd/even/odd 24+30+30 case.

An even 4-by-11 base has leaves of degree two or four,
by connectivity and the maximum degree four. Its 14
missing edges therefore occur as seven omitted pairs.
Enumerate six omitted-pair multiplicities summing to seven;
each hub must have an odd omission count (the initial
degree is eleven), and hub permutations act on the six
pair positions. Each orbit has a canonical least tuple.
After filtering for connectivity and line-graph minimum
degree six there are six profiles.

Apply the [rational sector and multiplicity method](../2026-12-07-order-325-two-more-ordinary-packings/PROOF.md).
The script exhausts the spanning-tree bit projections,
cross-checking from another root, then verifies the
following rational comparisons after accounting for
all positive deficits by the established multiplicity
caps. Here w is the sum of hub coordinates; B is the
whole leaf side and X the seven degree-two leaves; u_X
is the sum of their coordinates. With v_J the squared
zero-sum projection onto side subset J, use
(3/2)w for K4,6 and
(658/505)w−(24/505)u_X+(781/1515)v_B+(84/505)v_X
for all six 4-by-11 profiles. The lower bounds on the
sum of squared low projections are 471/5 and 72366/505,
respectively. The compressed-frame formula gives
fractional middle traces of at least 1314/625 and
168516/63125. With two of the latter the bound totals
469746/63125>6, contradicting the trace budget because
the three spans are orthogonal. This does not exclude
the entire spectral row.
