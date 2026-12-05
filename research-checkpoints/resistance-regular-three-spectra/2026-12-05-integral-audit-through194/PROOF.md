# Combining the corrected arithmetic and exact finite certificates

The first integral candidate roster after order 179 is reproduced
by both corrected conservative enumerators and compared with both
historical enumerators, retaining only the integral lines of the
historical output. There are exactly 35 integer candidates at
180–186, 13 at 187–191 and 47 at 192, exactly the rosters covered
by the corresponding existing verified checkpoints:

- [Orders 180–186](../2026-12-05-order-180-186): exact screens and
  projector-basis graph certificates.
- [Orders 187–191](../2026-12-05-order-187-191): exact low-rank
  and line-graph packing certificates.
- [Order 192](../2026-12-05-order-192-complete-audit): all
  47 integral spectra mapped to their exact graph certificates.

The comparison is byte-for-byte after sorting on complete
degrees, roots, multiplicities and high-class population.
There are no further integer candidates at orders 193 or 194.
It is essential that the historical numerical projector bug
was confined to quadratic candidates; this checkpoint does
not use either historical enumerator to exclude quadratic types.

The [corrected projector derivation](../2026-12-05-quadratic-projector-correction)
allows additional quadratic cases. The revised two enumeration
paths agree on all such cases at 180–194, and every row is
excluded by the exact
[rank-one separator](../2026-12-05-rank-one-quadratic-closure/PROOF.md),
whose unchanged Python checker is replayed for the subset here.
The spectrum-type dichotomy follows from the same integer
characteristic-polynomial obstruction used in these audits:
an irreducible cubic would force equal multiplicities and
violate the second symmetric-sum bound. Thus the integer and
quadratic branches are exhaustive.

Combining these exact arithmetic-coverage checks and verified
graph certificates with the
[consecutive audit through 179](../2026-12-05-integral-audit-through179)
excludes all orders through 194. The finite minimum order
is therefore at least 195, conditional only on being an
example of the stated class, not on finding one at 195.
