# Four-heavy case, dimension 7 and k=3

The main theorem is
`AWGNFourRayCrossReindex.physical_four_heavy_prefix_from_limits`
(declared in the `AwgnCompletion` namespace). It gives the asymptotic
lower bound 24 when the first four normalized centroid directions have
zero weights and nonzero limits, the fifth has finite normalized centroid
weight fixed to one, and the limiting axes are canonical. The paired unit
sites and cross-score cap are those of the existing seven-dimensional
geometric reduction.

The four heavy directions are classified as two opposite pairs on
perpendicular lines, regardless of the ordering of the four directions.
The proof relabels sites and the corresponding leading coordinates,
without changing any ordered energy or breaking the canonical limit. It
constructs the two cancelling convex combinations on a common tail,
chooses the rotation sign from the oriented area (no handedness
hypothesis), and derives all the balance, divergence and finite-receiver
hypotheses used by the existing error transfer. It discharges eventual
Gram invertibility within the proof. Three distinct physical cross pairs
then give the lower bound.

The full seven-dimensional global dispatch still needs the degenerate
three-heavy case, general identification/reindexing of heavy indices and
canonical limit preparation. This packet is not the full original
conjecture and is not an independently approved GitHub revision.

Exact replay:
```sh
python3 scripts/verify_four_ray_closure.py
```
It checks six rational stereographic pairs-of-pairs configurations across
both orientations, exact weighted cancellations/orthogonality and the
three-edge bound with the clipped affine score. For each it independently
checks that all 24 orders of the four heavy labels (paired with the same
leading coordinate permutations) preserve ordered energy. These are
finite checks, not extrapolation to the asymptotic theorem.
