# Order 187: one of twenty E7 components remains

This records a partial exclusion in the surviving rank-eight spectrum.
It does not exclude all E7 components and does not raise the lower
bound above 187. Ordinary line-graph components remain under study.

## Reproduce

Run `bash replay.sh` with C++20, Python 3 and SymPy. The checker
recovers the 27 root vectors and all six generating reflections,
replays the orbit enumeration, and verifies exact integer linear
infeasibility certificates. The floating-point certificate finder
is not run. The integer checker is shared with the earlier 180–186
checkpoint under the same branch.

## What is covered

The only E7 center remaining after the E6 checkpoint is the
norm-squared 3/2 minuscule weight. Its root slice has 27 vertices of
degree 16, so at most 25 can be selected (one deletion cannot bring a
remaining row down to degree 14). The normalized row-sum norm bound
requires at least 14. A surviving induced component has degrees in
10, 12, 14. The six simple reflections fixing the weight preserve
every pairing, so selecting a representative of each generated
orbit loses no candidates. Full E7 rank is not a filtering assumption
at this step; retaining some smaller-rank subsets is safe.

The solver uses these necessary conditions:

1. Each low projection has norm at most 3 and integral pairings
   with the simple E7 roots. Cauchy–Schwarz limits each pairing to
   -2 through 2. Pairings on the selected high rows are 0 or 1.
   Its E7 neighbor count h and outside-high count k satisfy h+k<=14
   and h+k even, by the low-neighbor parity identity.
2. Write w for the normalized full Gram-row sum, c for its E7
   projection, T for the other high rows and s_T for their sum.
   Then u=w-c has squared norm 19/2. If delta=u-s_T/16,
   (u,delta)=(m-14)/16 and ||delta||²<=(m-14)/16 because each row
   in T has at least one low neighbor. A low residual's pairings
   with u and delta are respectively 1-(c,r) and 1-(c,r)-k/16.
   An enlarged Gram entry for delta (at its upper bound) is valid
   for necessary conditions. Schur complements of this 2x2 block
   restrict compatible low pairs and their possible adjacencies.
3. The normalized sum rule fixes all seven integer pairings of
   the low projections' sum. The full frame eigenvalue bounds are
   6||z||²+(w,z)² and 15||z||²+2(w,z)²/11 for direction z; the
   trace bounds are the corresponding sums over the E7 span.
   A norm-2 low projection has at most two copies by antipodality
   of its unit residuals, or at most one unless its center pairing
   is 1. For norm 3/2 and center pairing 1/2, residuals pair either
   to -3/2 or -1/2. The antipodal value is impossible with their
   common nonzero pairing to u. At four copies the residual sum
   would be zero, also impossible, giving a cap of three.
4. The spectral L³ identity counts triangles at a high row with
   b low neighbors as (123-b)/2, and at a low row with a low
   neighbors as 38-a/2. There are no high edges between components.
   The checker uses the known E7 internal edges and the candidate
   low neighborhoods to bound the remainder. In the final stage
   it introduces actual low-edge counts between projection profiles,
   and uses exact triangle counts on the E7 rows. A low-row triangle
   bound retains the number of common E7 neighbors and bounds common
   outside-high neighbors by the smaller of the two k values.

Twenty orbit representatives pass the induced-degree test. The
projection/triangle witnesses exclude fifteen; exact edge-count
witnesses exclude four more. The sole open representative is the
18-vertex mask 1572860 under the included root order. The conditional
residual certificates exclude some profiles in that representative,
but do not close it.
