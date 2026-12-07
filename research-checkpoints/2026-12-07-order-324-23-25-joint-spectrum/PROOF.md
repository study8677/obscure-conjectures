# Joint spectral bounds on high components of the degree-23/25 row

Use the [order-324 degree-23/25 row](../2026-12-07-order-324-23-25-component-caps/PROOF.md). The Gram matrix Q has eigenvalues 27 (once), 23 (seven times), 9 and 0. Its unit eigenvector for 27 is U=1/18 times the all-ones vector (each row sums to 27). Hence Q≤23I+4UUᵀ in the positive-semidefinite ordering.

For any high component i let m_i be its number of highs, A_i their principal Gram block, and C_i the squared norm of the projection of the Gram vector P onto the span of these highs (P pairs to one with every vertex). The sum of the high Gram vectors in component i has dot m_i with this projection. Its squared norm is therefore at least m_i²/C_i by Cauchy–Schwarz. Thus the unit indicator of the component, in the original vertex-index space, has Q form at least m_i/C_i. Unit indicators for distinct components are orthogonal and pair to zero under Q because there are no between-component high edges. The square of their pairing with U is m_i/324.

Compress the inequality Q≤23I+4UUᵀ to these unit indicators, and subtract the smaller lower diagonal from its upper side. This gives the necessary matrix inequality
`diag(m_i/C_i) ≤ 23I + (sqrt(m_i m_j)/81)_{i,j}.`
In particular m_i≤1863 C_i/(81−C_i), since C_i≤||P||²=12<81. Moreover, if r_i is the rank of A_i and p_i is the number of its eigenvalues strictly above nine, then for p_i≥1,
`2 m_i ≤ 9 r_i + 14 p_i + m_i/81.`
To see this, choose an orthonormal set of eigenvectors for those p_i eigenvalues, supported on the component. Sum Q≤23I+4UUᵀ over that set; the squared projection of U to the set's span is at most m_i/324. The other nonzero eigenvalues contribute at most nine each, and the diagonal trace is 2m_i. For p_i=0 one has the stronger 2m_i≤9r_i directly.

## A two-component profile ruled out

In the ordinary bipartite case with base sides of sizes a,b, the incidence span is the orthogonal complement of the vector with +1 on the first side and −1 on the second. Projection of the all-halves vector onto this span has constant values b/(a+b) and a/(a+b) on the two sides. This is the unique vector in the span that pairs to one on all edges, so its squared norm is C=ab/(a+b).

Consider the profile with one component of base sizes 9,9 and 81 highs, and a second of base sizes 8,20 and 140 highs. This has the full 221 high vertices. For these components C values are 9/2 and 40/7, so the lower diagonal entries in the joint bound are 18 and 49/2. The upper-minus-lower matrix must be positive semidefinite. Its diagonal entries are 6 and 37/162, and its off-diagonal squared is 140/81. Its determinant is −29/81, a contradiction. The individual one-component upper bounds alone do not rule out this pair. This excludes only the stated profile, not the full spectral row.
