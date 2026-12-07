# No C7 when the other components are complete bipartite or cocktail-party

Fix the order-325 degree-36/37 row. Assume every high component
is either an ordinary complete bipartite base (including
stars) or a singleton-petal cocktail-party component. We
exclude C7 in this family. Use the
[complete-bipartite size/projection rules](../2026-12-07-order-325-one-complete-base-with-stars/PROOF.md)
and [cocktail-party projections and half counts](../2026-12-07-order-325-petal-rich-trace/PROOF.md).

A C7 half has squared norm two, common charge 1/2, and
seven high neighbors. It must touch another high component
for parity. Nonzero projections cost at least 7/8, so it
can use only one other component, its target. An integral
cocktail mark has even high count and another cocktail
half costs at least 5/4, so the target is a complete
bipartite base with both parts odd. Write those parts as
a≤b, v=a+b≥8. Its marked-subset projection must have
squared norm at most one, hence its nonempty mark count
is either one or v−1, from q=k−k²/v. The latter is possible
only for a star, and marking every leaf is the same
projected vector as marking the hub. Thus each projection
at a target is the projected indicator y_i of a single
site i. Set ε_i=+1 on the a side and −1 on the b side.

## All targets provide combined orthonormal labels

For two C7 halves with the same target, the target dot
is δ_ij−ε_iε_j/v and the residual dot has absolute value
at most 1/v, since each residual has squared norm 1/v.
The C7 dot is a half-integer (zero for distinct sources).
The combined error from the target integer δ_ij is at
most 2/v<1/2, so the C7 dot is integral. The residual dot
must then equal ε_iε_j/v. Thus all residuals for a used
target agree with a fixed r up to the sign ε_i. The sign
of r is chosen so that its common charge is
1/2−b/v. For halves on different targets, the only
component dot is the C7 contribution; the residual dot
has absolute value at most 1/8, hence must be zero.
The used target residual lines are mutually orthogonal.

For every site of a used target define e_i=y_i+ε_i r,
even if that label is not used. Within each target these
are orthonormal by the signed projection formula.
Between distinct targets they remain orthogonal. Also
each e_i has full common dot 1/2. Any actual C7 half low
is its C7 projection plus one such label vector.

For each source, its half lows therefore have distinct
seven-private-sign words. Pairwise distances are even
and in {2,4,6}; distance six requires the same label.
The distance-six graph has degree at most one, since
two six-flips of a word would have distance two from
each other and need the same label, which forbids
distance two. The positive character kernel 2K₂+K₃
has values 77,−3,−3,13 at distances 0,2,4,6. Positivity
follows by expanding it as sums of squared coordinate
characters, as in the
[earlier mixed-star proof](../2026-12-07-order-325-seven-cocktail-star-mixtures/PROOF.md).
For h words and N6 ordered distance-six pairs this gives
0≤77h−3h(h−1)+16N6≤93h−3h(h−1), and h≤32.
The owner charge h/2+m=39−14=25 therefore requires at
least nine integral owner marks m for each C7 source.

## An owner mark cannot coexist with a used target

Take an integral owner mark x on a C7 source and any
target used by one of its half lows. Their full dot
equals 1/2+x·e_i for the witnessed label i, so this
label coordinate is ±1/2. For all sites of the target,
the complete-bipartite projection formula gives
x·e_j=1_{j∈K}+ε_j z, with K a marked subset of just
one side and a common scalar z. Hence every coordinate
is a half-integer. The label span is perpendicular
to the owner axis. The squared norm is at least
1+v/4, forcing v=8, since v≥8. All eight coordinates
are ±1/2 and consume the remaining norm. Unit common
pairing forces four positive and four negative signs.

The targets of size eight with odd parts are K1,7 and
K3,5. The sign formula forces z=±1/2, as otherwise
the unmarked side already violates the coordinate cap.
Starting with z=−1/2 gives b>4 positive coordinates,
and marking can only flip a negative sign to positive.
Thus z=+1/2 and K lies on the b side, with |K|=4−a.
Each owner mark is now determined by its marked subset
K. Two such vectors have full dot a−1+|K∩L|. For K3,5
this is at least two, so at most one owner mark occurs.
For K1,7 the marks are triples of seven sites and may
share at most one site, so at most 21/3=7 occur.
Neither target allows the required nine owner marks.

Every C7 has half lows, so it must use a target; all
possible targets lead to a contradiction. This is an
exclusion of C7 within the stated family, not a claim
about other kinds of target or the full spectral row.
