# The 15+26+43 ordinary bipartite packing cannot occur

In the degree 36/37 row at order 325, take a component
with complete bipartite base K3,5, one with an all-even
4-by-12 base of 26 edges, and one with an all-odd
5-by-11 base of 43 edges. These are ordinary components,
i.e. line graphs of the specified bases.

For the even 4-by-12 base there are eleven degree-two leaves
and one degree-four leaf. Each degree-two leaf omits a pair
of hubs. Enumerate the six pair counts summing to eleven,
keeping even omission totals per hub. Quotient the hub
permutation group and discard disconnected bases or bases
whose line graph has degree below six. Four profiles remain.

For the odd 5-by-11 base, leaves may have degree 1, 3 or 5.
Twelve edges are missing. With k degree-one leaves there
are 6−2k degree-three leaves, for k=0,1,2,3. The omissions
are thus k four-element sets and 6−2k pairs. Enumerate both
multisets, require even omission totals at each hub, and
take the lexicographically least combined multiset in
each hub orbit. Nineteen profiles remain after connectivity
and the minimum line-degree check.

Use the [sector and multiplicity method](../2026-12-07-order-325-two-more-ordinary-packings/PROOF.md),
with exact Fraction arithmetic. Let w be the hub
coordinate sum and u_B,v_B the leaf coordinate sum and
leaf zero-sum squared norm. Let u_X,v_X be the corresponding
quantities for just the degree-two leaves in the even base.

* The K3,5 comparison form is (7/5)w+(1/4)v_B.
* In the even base, use (91/64)u_B−(3/16)u_X+
  (3/16)v_B+(33/64)v_X.
* In the odd 5-by-11 base, take the better bound from
  (15/11)w+(79/144)v_B and (15/11)u_B+(79/144)v_B.

For each retained bit projection, charge its positive
deficit from the form by the residual multiplicity cap.
Summing and minimizing the bounds across profiles gives
low traces 657/8, 5139/32, and 236975/1584 or greater.
The compressed-frame formula then gives fractional
middle trace lower bounds 339/200, 10687/4000, and
139757/39600. Their sum is 3126803/396000>6, exceeding
the trace budget of the full graph, because the three
component spans are orthogonal. This excludes only the
specified packing.
