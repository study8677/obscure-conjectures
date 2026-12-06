# Integral projection and trace bounds on ordinary base components

The [attached-component exclusion](../2026-12-06-order-288-no-attached-components/PROOF.md) leaves pure ordinary line-graph components in all four open order-288 spectra. Consider a connected nonbipartite base graph of order B, with its high rows eᵤ+eᵥ for base edges. They span the B coordinate axes: on an odd base cycle, the unsigned incidence combinations generate the axes on the cycle, and propagation along edges reaches the remaining hosts. Use this span S in the Gram realization of Q=cI−L, where c is the largest root.

Every low's projection x on S satisfies xᵤ+xᵥ∈{0,1} along each base edge. Along an odd cycle this forces the initial coordinate to be a multiple of one half; connectivity then forces all coordinates integral or all strictly half-integral. Since a low has squared norm c−d=3, strictly half-integral coordinates are impossible for B≥13. For an integral projection, ||x||²≥sum of its coordinates, by m²≥m for every integer m. The same inequality holds for every high projection: the component's own rows have squared norm and coordinate sum both two, and other high components are orthogonal.

The normalized sum w of the full Gram rows, divided by c, has squared norm n/c and pairs to one with every vertex row. Its projection to S has coordinate 1/2 at every host: the equations wᵤ+wᵥ=1 determine those coordinates uniquely on a connected nonbipartite base. Summing the inequalities for the projected vertex rows therefore gives trace of the projected Gram operator at least cB/2.

For an upper bound, the Gram operator on the row span has eigenvalue c on the direction w, eigenvalue c−a of multiplicity r (the multiplicity of the smallest positive root a), and eigenvalue c−b on the rest of its row span. Relative to c−b, the direction w adds b times its squared unit projection B/(4||w||²), and the c−a eigenspace adds at most (b−a)r. Hence
```
(c/2) B ≤ (c−b) B + bc B/(4n) + (b−a)r.
```
The exact replay checks this inequality for each row. It excludes all B≥13 in the degree-41/42 row and both degree-45/46 rows. The degree-33/34 row permits only 13, 14 or 15 such hosts if it has a nonbipartite base component with B≥13. The inequality also applies below 13 if all low projections in that component are integral. This is a structural bound, not an exclusion of any entire spectrum.
