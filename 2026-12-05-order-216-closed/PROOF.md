# The final order-216 spectrum is impossible

The remaining spectrum (2^{[8]},12^{[67]},18^{[140]})
has 100 degree-16 highs and 116 degree-15 lows.
The [component census](../2026-12-05-order-216-only-min-e7/PROOF.md)
requires five E7 components with squared center norm 3/2
and sizes 18, 20 or 22. At least one has size 20: otherwise,
with a size-22 count (a), their total would be (90+4a),
which cannot equal 100. We show that no size-20 component
has a feasible population of low projections.

Use the E7 Cartan coordinates of the prior check and reflect the
center to the unique dominant point of squared norm 3/2,
with simple-root products ((0,0,0,0,0,1,0)). Its slice contains
27 roots. Every set of 20 of them is a candidate high set.
For its high subgraph (edges are root product one), put
(k_v=16-deg_H(v)). The previous bounds require that each
(k_v) is 0,2,4 or 6. If (e_v) counts high-only triangles
incident to (v), the total triangle formula and the
mixed-edge codegree cap give
(0le73-k_v/2-e_vle7k_v). This is necessary since every
non-high-only triangle at (v) contributes at least once
to the sum of codegrees of the (k_v) mixed edges.
The degree test leaves 13,662 masks and all pass this triangle
test. Simple reflections whose simple roots are orthogonal
to the center preserve the slice and adjacency. Exploring
these permutations gives four orbits of sizes 2592, 4320,
270 and 6480, so one representative per orbit suffices.
It is not necessary to identify all isometries.

For each representative, enumerate all dual vectors of
squared norm at most three, by dominant points and Weyl
reflections as in the previous check. Every low projection
has incidence entries 0 or 1, has at most 15 incidences, and
cannot touch a high with (k_v=0). A nonzero projection has
at least one incidence because the highs of an actual E7
component span its lattice. For each incident high the
number of its high neighbors in the incidence support is at
most 7 by the mixed-edge codegree cap. An odd-sized support
requires the low to touch another component, so the squared
projection norm must be 3/2, as shown in the prior check.
If the support has size greater than six, the projection
cannot repeat: two lows would share more than six highs.
Also, for a projection with squared norm (a), the bound
on a repeated projection from the prior check gives
multiplicity at most floor(2/(a−1)), and no multiplicity
may exceed any incident high's mixed degree.

The independent population loop checks every integer
multiplicity vector in those bounds. It imposes both the
mixed degrees and the vector equation
$$
sum_p m_p p = 18z-sum_{vin H} v.
$$
The latter follows by projecting the full sum of Gram vectors
onto this component. Orthogonal high components contribute
zero, and a low with zero projection also contributes zero.
The script uses integer coordinates by multiplying through
by the inverse Cartan denominator. Each of the four systems
has zero populations, so the final order-216 spectrum is
impossible.

The previous [arithmetic and structural screen](../2026-12-05-orders-216-220-screens/PROOF.md)
already excludes orders 217, 218 and 219. Combined with the
earlier checkpoints through 215 and the remaining order-216
exclusions, the finite lower bound is now 220. This is not a
solution of the unrestricted existence question.
