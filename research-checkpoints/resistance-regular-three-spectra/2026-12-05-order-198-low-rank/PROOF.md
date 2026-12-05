# Order 198: simple and rank-two spectra

The corrected integral screens agree on 16 rows.
The [previous exact rank-one and rank-two tests](../2026-12-05-integral-audit-through104/PROOF.md)
exclude the nine simple spectra as nonsquare and leave
seven others. These include four rank-two spectra, of
degrees 37/42, 40/42, 50/52 and 51/52.

Their integral frames at roots 3, 6, 5 and 6 have
scales 3690, 3078, 1911 and 1824. The first three use
a maximum-volume high-only basis: the low traces
280, 1456 and 1302 are below the scale. The fourth
uses a low-only basis because the high trace is 336.
The usual determinant and exact profile rules are
explained in the [order-149 audit](../2026-12-05-integral-audit-through149/PROOF.md).
The regenerated basis counts are 2, 3, 2, and 4.
Projection or exact integer Farkas certificates close
all but a single 50/52 basis. Its exact maximal-support
replay closes two cliques; the remaining graph, if
any, must have the following profile support.

## The rank-two three-direction obstruction

There are 105 high and 93 low vertices. The high
directions have squared norm 24, and the three
possible high profiles have mutual product \(-12\).
Every low profile has products \(18,-6,-12\) in
some order with the high directions; the exact
support replay verifies this shape. Consider any
of the three potential high directions, even if
not occupied. Let \(h\) be its high population,
and \(A,B,C\) the low populations at products
\(18,-6,-12\). Since \(A+B+C=93\), zero first
moment and the exact second moment \(1911\cdot24\)
give
\[
 5A+B=396-6h,\qquad 5A-3B=482-12h.
\]
Hence \(A=(167-3h)/2\). In particular \(h\) must
be odd, so each of the three high types occurs.

A high vertex has neighbor deficit \(5\cdot24=120\).
Every other profile costs at least six, so it
has at least 32 same-type neighbors and each type
has size at least 33. A nonedge between different
high types has zero common neighbors, since the
shift is 12. A cross-type edge \(uv\) would force
\(v\) to be adjacent to every same-type neighbor
of \(u\): otherwise that vertex and \(v\) would
have common neighbor \(u\). This would give \(v\)
at least 33 neighbors of deficit 36 each,
which is impossible. Thus all high edges stay
inside a high type.

Take the smallest of the three high types, of
size \(33\le h\le35\) because their total size
is 105. Each of its vertices has at least
\(53-h\ge18\) low neighbors. If one low neighbor
has product \(-6\) or \(-12\), the deficit is
at least \(6\cdot18+24>120\), impossible.
Accordingly each vertex has exactly 20 low
neighbors, all in the \(A\) pool, and 32
same-type high neighbors.

If \(h=33\), the type induces a clique. Its
adjacent pair has total codegree 42, so after
31 internal common neighbors it has 11 common
low neighbors. With 660 low incidences and
squared incidence sum
\(660+2\cdot11\binom{33}{2}=12276\), Cauchy–Schwarz
requires at least \(\lceil660^2/12276\rceil=36\)
low neighbors in the pool. But \(A=34\).

If \(h=34\) or 35, the type has a nonadjacent
pair. It has at least \(66-h\) internal common
neighbors out of total codegree 36, leaving at
most \(h-30\) common low neighbors. The union
of its two low neighborhoods has size at least
\(70-h\ge35\), while the available pool has
\(A\le32.5\). This is impossible as well.
