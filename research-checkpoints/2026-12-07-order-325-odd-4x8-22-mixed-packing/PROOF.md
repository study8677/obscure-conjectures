# The 14+22+22+13+13 packing with odd bipartite bases is impossible

In the order-325 degree 36/37 row, consider one 14-high
cocktail-party component, two ordinary components with odd
4-by-8 bases and 22 edges each, and two ordinary 13-edge
stars. Their component spans are orthogonal.

For the odd 4-by-8 base, seven leaves have degree three and
one has degree one. Label its only neighbor hub zero.
Each of the seven degree-three leaves omits one hub. The
hub zero has degree at least seven (its degree-one edge
has line-graph degree at least six) and odd degree
8−t₀, so its omission count is exactly one. The other
hubs have odd degrees 7−tᵢ at least five, from the same
line-degree minimum on edges to degree-three leaves.
They omit at most two each, and their omission counts
sum to six, so each omits exactly two. This determines
one base up to leaf permutation.

Using the [rational sector replay](../2026-12-07-order-325-two-more-ordinary-packings/PROOF.md),
compare the squared norm of each projected low to
(11/8)w+(5/12)v_B, where w is the hub coordinate sum and
v_B is the squared zero-sum leaf-side projection. Apply
the outside-charge and short-residual parity filters, then
bound the sum of all positive deficits by the exact residual
multiplicity caps. The script gives low trace at least
6191/48, hence fractional middle trace at least 15451/6000.

For a 13-edge star, a projection marking k leaves has
q=k−k²/14, hub coordinate w=k/14, and leaf zero-sum
squared norm v_B=k−k²/13. Therefore q=w+(13/14)v_B.
The low hub sum equals 39·13/14−13 and the low leaf-sector
trace is at least 8·12. These give low trace at least 1573/14
and fractional middle trace at least 1261/1750.

The [cocktail-party component lower bound](../2026-12-07-order-325-petal-singleton-base-only/PROOF.md)
is 97/125. The five bounds sum to
97/125+2·15451/6000+2·1261/1750=154717/21000>6.
This contradicts the shared fractional trace budget and
rules out the specified packing only.
