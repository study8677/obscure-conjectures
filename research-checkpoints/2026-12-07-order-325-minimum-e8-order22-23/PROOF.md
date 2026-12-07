# Minimum-cost E8 sections with 22 or 23 highs

These are component restrictions in the two order-325 spectral rows,
not exclusions of either row. Use the
[24-high checkpoint](../2026-12-07-order-325-minimum-e8-order24-trace/PROOF.md)
for the E8 root section with common projection p of squared norm two,
the affine deficit enumeration, and the compressed-trace identity.

In the 28 complementary root pairs {r,p−r}, omit 5 or 6 pairs.
The 63 root reflections perpendicular to p act by permutations on
the complementary pairs. The checker enumerates all relevant omission
sets and proves each orbit count by explicit reachability. The parity
rules differ because the two selected section sizes have opposite parity.

## 23 highs: every full-rank component is ordinary

For 23 sites, changing the selected root in the positions flagged x
changes the degree parity at site i by Σx+xᵢ. One can switch exactly
the initially odd sites; the only other all-even orientation is its
simultaneous reversal. This reversal is the isometry
v ↦ (v·p)p−v, which fixes p and maps each root to its complementary root.
The checker retains the representative if its minimum induced degree
is at least six, a necessary condition. It finds three omission orbits,
with sizes 30240, 7560 and 24192.

For their representatives, exact rational elimination on the selected
roots gives ranks eight, seven and eight, respectively. In each
rank-eight case select eight independent roots and solve the systems
for all possible bit values on that basis. Retain projected vectors
with squared norm one and p-dot 1/2 that pair to bits on every selected
root. Exactly eight survive. They are orthonormal, and every selected
root has exactly two coordinates one and the other six zero in that
basis. The selected roots are therefore ordinary line-graph vectors.
No genuinely nonordinary minimum-cost E8 component can have 23 highs.

## 22 highs: charge a positive fractional trace

With 22 selected pairs, switching changes all degree parities by
the same bit. There are two orbits of omissions for which the
reference parities are all equal, of sizes 1008 and 5040. For each
representative run the exact affine deficit calculation from the
24-high checkpoint: for a projection y use s=p·y, q=y·y, and retain
only q<2s and q≤3. On seven reference roots independent together with
p, choose affine values from {0,1,s,s−1}. Intersect the remaining
affine constraints as in the earlier proof. If there is no isolated
s, full rank and the uniqueness of each orientation for s outside
{0,1,2} again imply that testing s=1,2 is sufficient.

In each orbit the only deficit with s in {1,2} is y=p. Among the
other projections, the forced orientations of even induced degrees and minimum degree
six or more admit only deficits of type (s,q)=(3/2,2). In both orbits
there are 72 such orientations, each with eight of these projections.
For each, the eight p−y give an orthonormal basis in which every root
has ordinary line-graph coordinates. A nonordinary component thus
admits only the central deficit y=p. Checking these orientations
does not require enumerating all switches: every noncentral deficit
forces all switches at once.

Both q=2 deficit types have s≠1, so each occurs at most once, as shown
in the earlier checkpoint by the opposite-unit-residual argument.
Total deficit D is at most ten for any 22-high section and at most
two if it is nonordinary. The 22 high terms in the trace cancel
the 22 high terms in the p-dot sum, giving the same lower bound
4M−D on compressed trace as before. The fractional middle-trace
bounds for 32/33 and 36/37 are 262/105 and 334/125. If the component
is genuinely nonordinary, they improve to 302/105 and 374/125.
