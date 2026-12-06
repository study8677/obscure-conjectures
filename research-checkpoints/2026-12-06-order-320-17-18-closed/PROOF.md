# The remaining order-320 degree-17/18 spectra are excluded

This closes the seven outstanding spectra at order 320 with degrees 17 and 18 and positive roots 4, 12, 20. By the [earlier structural reduction](../2026-12-06-order-320-17-18-e7-only/PROOF.md), every high (degree-18) component in the Gram matrix (Q=20I-L) must generate an E7 root lattice. Its induced high degrees lie in ({11,13,15}), and high-pair codegrees are at most ten on edges and six on nonedges. Common highs within the component alone must obey those same caps.

## Exhaustive center directions

Let (c=sum_v q_v/20) be the full center of squared norm 16, pairing to one with every Gram vector. Its projection (w) into a given E7 component span is nonzero and belongs to the E7 dual lattice, since its products against the selected lattice generators are one. Apply a Weyl isometry to put (w) in the closed dominant chamber. Use the simply-laced Cartan matrix (A) for the chain on simple roots (0,1,2,3,4,5) with vertex 6 joined to vertex 2. Then (k), the vector of products with the simple roots, has nonnegative integer entries, and
[
0<|w|^2=k^{\mathsf T}A^{-1}kle16.
]
The inverse has strictly positive entries, so each (k_i^2(A^{-1})_{ii}le16). The generator checks this bounded Cartesian product exactly, retaining the 26 vectors obeying the full norm inequality. It generates the 126 E7 roots by taking the reflection closure of the simple roots. For each (k), the possible actual highs are the roots of simple-coordinate vector (x) with (k\cdot x=1). Their pairings are (x^{\mathsf T}Ay). Distinct selected roots never have negative pairing and pair by one precisely when adjacent. Their number is at most 28: the squared Gram of their tensor squares is the original Gram plus (2I), positive definite, and the symmetric-square space has dimension 28. Their number is at least twelve by minimum high degree eleven.

## Two exact subset checks

For every root slice the main checker considers inclusion and exclusion of a candidate. It removes candidates having negative product with an already selected root or whose selection would exceed an already saturated selected degree or selected-pair codegree cap. It also removes candidates with fewer than eleven potential neighbors in the union of selected and remaining roots, and rejects if any selected vertex cannot still reach an allowed odd degree. These operations cannot remove any completion. Each terminal set has been checked for the cardinality, adjacency, pair codegree, and degree requirements above. None passes.

The second checker first strips the 11-core, since every valid set is in that core. Only four directions have a nonempty core. It then checks both inclusion and exclusion in fixed index order. It does not propagate cap saturation or enforce potential future degree parity; it rejects only known upper-bound violations, a selected vertex with fewer than eleven possible neighbors, impossible cardinality, and even degrees at the terminal check. It independently finds no completion in any of the four nonempty cores. Neither check needs to impose the additional requirement that the subset span E7, so the emptiness result also applies with that requirement.

Consequently E7 cannot occur, contradicting the requirement at every high vertex. All eight rows in this family are now excluded, including the 284-high row previously removed. Thirteen candidates at order 320 remain, and no conclusion is claimed about them or the full open problem.
