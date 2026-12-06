# Spectral and rank-one screens for orders 302–306

The [two exact spectral enumerations](../2026-12-06-orders-296-300-screens/PROOF.md) agree on counts 29, 1, 14, 1 and 35 for orders 302 through 306. The [rank-one projector identity](../2026-12-06-order-282-final-exclusion/PROOF.md), also used in that earlier batch, applies when the integer root (a) has multiplicity one. Let the other two roots have sum (s) and product (t), and put (D=a^2-sa+t>0). If the degree is (d), the diagonal of the integer symmetric Gram matrix
[
G=n(L^2-sL+tI)-tJ
]
is (n(d^2+(1-s)d+t)-t). The positive rank-one matrix (G) has sole nonzero eigenvalue (nD). Let (A) and (B) be its lower- and higher-degree diagonal values. For mixed vertices, the absolute pairing must be (sqrt{AB}). A nonsquare (AB) contradicts integrality.

Where both diagonal values are positive, signs are signs of the one-dimensional Gram vectors. Two highs with opposite signs would give (G_{ij}=-B); for a nonedge this implies (t-Bequiv0pmod n), because (L_{ij}=0). The same congruence holds on an edge (all non-(J) entries are multiplied by (n)). Thus if that congruence fails, highs must share a sign. Even if it holds, if (B>t) such a pair cannot be a nonedge since its resulting codegree would be negative. Then opposite-sign high classes would be joined by all possible edges; the eigenvalue-(a) equation at a high in the smaller sign class forces (age2lceil H/2ceil), where (H) counts highs. Indeed all other vector values are at most that high's positive value after a possible global sign flip, so no neighbor gives a negative difference. The argument also works when (A=0), for which all low vectors are zero.

In either constant-sign case, the frame vectors must sum to zero since (Gmathbf1=0). If (A=0) this is impossible. Otherwise the difference in counts of the two low signs would have magnitude (Hsqrt{AB}/A). It must be an integer, at most (n-H), of the same parity as (n-H). Failing any condition excludes the row.

The replay checks whole integer tuples and performs these tests exactly, leaving counts 0, 0, 11, 0 and 12. Therefore orders 302, 303, and 305 are excluded; 304 and 306 are not. With the [order-301 proof](../2026-12-06-order-301-excluded/PROOF.md), the consecutive lower bound advances to 304, not 306.
