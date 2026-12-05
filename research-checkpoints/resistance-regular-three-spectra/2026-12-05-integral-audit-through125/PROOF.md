# Final four integral spectra at order 112

The [earlier rank-one and rank-two tests](../2026-12-05-integral-audit-through104/PROOF.md) leave four
candidates from the conservative integral enumerations of
orders 112–125. All four are at order 112; the degree, spectrum,
and multiplicity list is in `RANK_HIGH_INPUTS.txt`.

For degrees 11 and 12 at root 2, the scaled Gram norms are 1
and 3 and the scale is 72. In the rank-three case the degree-11
class has 60 rows; in the rank-four case it has 24. Their total
squared norm is below 72, so the degree-12 rows span the image.
Use maximum-volume bases of those rows. The rank-three replay
uses its integer moment bounds directly. The rank-four replay
uses the same Cauchy–Binet determinant bound as [the order-108
certificate](../2026-12-05-integral-audit-through111/PROOF.md),
together with finite exact profile enumeration.

For degrees 17 and 18 with roots 2,14,20, the rank-three scale
is 432 and the norms are 11 and 15. The 16 degree-18 rows have
total squared norm 240; the degree-17 rows span the image.
For degrees 19 and 20 with roots 4,14,22, the rank-three scale
is 720 and the norms are 5 and 21. The 12 degree-19 rows have
total squared norm 60; the degree-20 rows span the image.
The indicated class supplies a maximum-volume basis in each
case. The lower limits on Gram entries follow by substituting
the two degrees in the exact common-neighbor formula, and
the generator uses that formula's integer congruence as well.

## The last rank-four basis

The initial rank-four generator gives 157 bases. Integer
moments exclude 60; projection and rational linear certificates
exclude 96 of the remaining 97 without restricting compatibility.
For the one residual basis (zero-based generator row 78), we also
test maximal compatible subgroups.

Let (G) be the integral Gram matrix of a chosen row basis,
(D=det G>0), and (w) a profile of dot products with that
basis. Since the entries of (w) are integral, its residue in
the dual quotient can be represented by
(operatorname{adj}(G)wmod D). For any two profiles the
pairing is integral exactly when the corresponding numerator
given by the adjugate is divisible by (D).
The residues of a real solution generate the quotient of
its integral row lattice by the basis lattice. Its order
(m) satisfies (m^2mid D), since the enlarged lattice is
integral and has Gram determinant (D/m^2).

Starting with the basis subgroup, enumerate additions of
candidate residues whose representatives pair integrally with
the entire subgroup. A representative change by a basis vector
does not change this test. Form the additive closure and retain
it only if its order squared divides (D). Every actual support
can be built this way and is included in one of the maximal
groups: adjoining more compatible profiles only relaxes
the population and neighbor constraints. For row 78 there
are exactly three maximal compatibility supports, specified
in the replay. Each has an independently checked rational
contradiction among the moment and neighbor constraints.
