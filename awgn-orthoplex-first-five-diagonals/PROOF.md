# Three diagonals of the intermediate AWGN orthoplex conjecture

**Theorem.** Let `k≥3` and `n∈{k+1,k+2,k+3}`. In the notation of Nikola Zlatanov, [arXiv:2608.25805v1, Conjecture 1](https://arxiv.org/abs/2608.25805v1), the SNR-adaptive optimal leading coefficient is **`K*_{n+k,n}=4k(k−1)`**. In particular `K*_{7,4}=K*_{8,5}=K*_{9,6}=24`. No cases with `n−k≥4` are asserted.

We prove the Gaussian soft-energy statement directly. The original paper's Theorem 2 identifies that variational limit with the error coefficient. Section 6 reproduces the matching construction of the type in its Proposition 5.

## 1. Problem and compactness

Put `M=n+k`. The optimal maximum inner product is zero. An orthoplex subset gives at most zero, whereas if all off-diagonal Gram entries were strictly negative, the connected-block lemma in §2 would give Gram rank at least `M−1>n`. Thus the energy (27) of the source is, with `t=nγ/4`,

```
E_t(x)=Σ_{i≠j} exp(t〈x_i,x_j〉),      ||x_i||=1, x_i∈R^n.
```

Both orders of each pair are included. A fixed orthoplex subset bounds the minimum by `M(M−1)` for all `t`. To prove the lower bound, choose a sequence `t→∞` approaching the liminf of the minima and minimizers (continuous objective on a compact product of spheres). Pass to a further subsequence where `x_i→x_i^0` for every index. The total energies are uniformly bounded and therefore each distinct-pair inner product is at most `C/t` for a fixed `C≥0`. The limiting unit vectors have nonpositive pairwise inner products. It suffices to prove the lower bound on this subsequence. All uses of `o(1)` are along it, with fixed `n,k` and finitely many indices.

## 2. Connected-block lemma and the two possible ranks

Partition the limiting Gram matrix into the connected components of its strictly negative off-diagonal entries. Blocks are mutually orthogonal. A positive-semidefinite connected block is either positive definite or singular with a one-dimensional kernel spanned by a strictly positive vector. To prove the singular assertion, take any nonzero null vector `v`. The nonpositive off-diagonal entries give `|v|^T B |v|≤v^TBv=0`; positive semidefiniteness gives `B|v|=0` by orthogonal diagonalization. At a zero coordinate of a nonnegative null vector, its row equation forces every negative-edge neighbor to have zero coordinate. Connectivity propagates this to all coordinates, so `|v|` is strictly positive. Fix such a vector `u`. For any null vector `w`, subtract `λu` with `λ=min_i(w_i/u_i)`. The difference is nonnegative and null, and has a zero coordinate, so the same propagation makes it zero. This also covers a singleton: the diagonal is one, so it is never singular.

Let `r` be the number of singular blocks. Then the limiting rank is `M−r≤n`, so `r≥k`. Every singular block has at least two indices. Since `M≤2k+3`, we have `r≤k+1`. For each singular block `B_a` write its unique normalized positive dependency as `α_i>0`, `Σ_{i∈B_a}α_i=1` and `Σ_{i∈B_a}α_i x_i^0=0`. The unit-norm triangle inequality gives `α_i≤1−α_i`, hence `α_i≤1/2`, for every index in a singular block.

## 3. Project out the nonsingular blocks with a controlled energy loss

Let `L` consist of all indices in nonsingular blocks and `l=|L|`. Their limiting Gram matrix `R_0` is positive definite, since it is the orthogonal union of positive definite blocks. For large `t`, their vectors remain independent. Let `y_i` be the orthogonal projection of each remaining `x_i` onto the complement of the actual span of the vectors with indices in `L`. For `l=0` take `y_i=x_i`. Then `y_i→x_i^0`: the two groups are orthogonal at the limit, and the projection is continuous because the Gram matrix `R` on `L` converges to an invertible matrix. There are `N=M−l` projected sites, and the projected ambient dimension is `d=n−l`. The limiting projected rank is `M−l−r=d+k−r`.

We claim uniformly for distinct indices in the singular blocks that
```
〈x_i,x_j〉 ≥ 〈y_i,y_j〉−o(1/t),
and hence 〈y_i,y_j〉 ≤ (C+o(1))/t.                         (1)
```
Indeed the projection correction is `p_i^T R^{-1}p_j` with `p_i=(〈x_i,x_a〉)_{a∈L}`. Its coordinates tend to zero and are at most `C/t`. To bound the inverse entries, set every positive off-diagonal entry of `R` to zero, leaving `R'`; the difference has norm `O(1/t)` because of the same upper bound. Both matrices converge to `R_0` and are positive definite for large `t`. The inverse of `R'` is entrywise nonnegative: each column is the unique minimizer of `z^TR'z/2−z_a` for some coordinate `a`; replacing `z` by `|z|` cannot increase this objective, since the off-diagonal entries are nonpositive. The inverse difference identity `R^{-1}−(R')^{-1}=R^{-1}(R'−R)(R')^{-1}` and the uniformly bounded inverses then bound the negative parts of `R^{-1}` by `O(1/t)`). Each coordinate product of `p_i,p_j` has lower bound `−o(1/t)`, since in a negative product the positive factor is at most `C/t` and the other tends to zero. A bounded nonnegative inverse entry preserves this lower bound; a negative inverse entry times such coordinates gives at worst `−o(1/t)` because its magnitude is `O(1/t)` and the coordinates tend to zero. Summation over finitely many terms proves (1). The claim is immediate if `L` is empty.

## 4. Exactly k singular blocks: stable affine dependencies

Suppose `r=k`. There are `N=M−l=d+k` projected sites. At the limit they span dimension `d`; for all large `t` the projected span is also dimension `d` by continuity of a nonzero limiting minor and the upper bound from the projection. Form the matrix with columns `(y_i,1)`. At the limit it has rank `d+1`: the row of ones does not annihilate the limiting linear dependence `α` supported on one block, whereas the coordinate rows do. A nonzero limiting minor and the dimension bound give rank `d+1` for all large `t`.

Take the vertices `v_1,…,v_k` of a centered unit regular simplex in `R^{k−1}` (e.g. normalized restrictions of `e_a−(1/k)1` to the sum-zero hyperplane in `R^k`), and set `g_i^0=α_i v_a` on block `B_a`. The `k−1` coordinate rows of `(g_i^0)_i` are affine dependencies of the limiting columns, because each block has its positive linear dependence and the `v_a` sum to zero. Choose `g_i→g_i^0` with those rows affine dependencies of the actual projected sites: select one fixed `(d+1)×(d+1)` minor nonzero at the limit, fix the free coordinates in each row to their limiting values, and solve the selected equations using that minor. Its inverse varies continuously, so the solutions converge as claimed. The unselected equations follow because the selected rows span the row space.

On an unordered cross-block pair `i∈B_a,j∈B_b,a<b` let `w_{ij}=−g_i·g_j`. These weights eventually are positive and converge to `α_iα_j/(k−1)`. With `U_a=Σ_{i∈B_a}g_i⊗y_i`, the affine dependency (its vector part) gives `Σ_a U_a=0`. Using the Euclidean matrix inner product, we get
```
Σ_cross w_{ij}〈y_i,y_j〉=(1/2)Σ_a ||U_a||²≥0.
```
Normalize the cross weights to probabilities `q_{ij}`. Their limiting values are `α_iα_j / binom(k,2)`; hence the largest limiting probability is at most `1/[4 binom(k,2)]`. By (1), `tΣ_cross q_{ij}〈x_i,x_j〉≥−o(1)`. A simple weighted tangent inequality suffices: if `q_j` are probability weights and all are at most `q_max>0`, then
```
q_max Σ_j exp(u_j) ≥ Σ_j q_j exp(u_j) ≥ 1+Σ_j q_j u_j .
```
The first inequality uses positivity of the exponentials; the second uses `exp(u)≥1+u`. Apply it here with `u_{ij}=t〈x_i,x_j〉` and the largest actual cross weight as `q_max`. Its limiting value is at most `1/[4 binom(k,2)]`, and the right hand side is at least `1−o(1)`. Thus the liminf of the unordered cross-block sum is at least `4 binom(k,2)`. Doubling for the two orders yields `4k(k−1)`. Other terms in the full energy are nonnegative.

## 5. Exactly k+1 singular blocks: one missing dimension

Suppose `r=k+1`. The projected limiting rank is `d−1`. In each block choose positive probability weights `α_i(t)→α_i` giving the point `m_a` of smallest norm in the actual affine span of its projected sites. The following construction proves their existence and the positivity assertion. Omitting one reference site in a block from its difference list gives an independent list of limiting differences: a dependence between the differences would be a linear dependence between the limiting site vectors with total coefficient zero, whereas the linear nullspace of the block is spanned by the positive weights with total coefficient one. This difference list stays independent for large `t`. The least-norm affine point is obtained by orthogonally subtracting from the reference vector its projection on the difference span. Its affine coefficients are continuous, by the inverse Gram formula on that independent list. At the limit the affine point is zero and the coefficients are uniquely the given `α_i`; thus eventually all are positive. In particular `m_a→0`, and `m_a` is orthogonal to differences within its own block.

Let `D_t` be the span of the actual difference lists from all blocks. The limiting lists are independent jointly, since blocks are mutually orthogonal at the limit. Their total size is `N−r=d−1`, so `D_t` is a hyperplane in the projected `d`-space for large `t`. Let `M_t=max_a||m_a||→0`. For different blocks `a,b` and a site `j∈B_b`, averaging (1) over `i∈B_a` gives `〈m_a,y_j〉≤C'/t` for a fixed `C'≥0`. Its weighted average over `j∈B_b` is `〈m_a,m_b〉`. If every weight in the block is at least `c>0` (valid uniformly for large `t`), the difference between the upper bound `C'/t` and any individual value is at most `(C'/t−〈m_a,m_b〉)/c`. Therefore the inner product of `m_a` with any difference vector from block `b` has absolute value at most `(C'/t+||m_a|| M_t)/c`. For differences in block `a` it is zero.

Decompose `m_a=δ_aν_t+p_a`, with `ν_t` a common unit normal to `D_t` inside the projected space and `p_a∈D_t`. The Gram matrix of the fixed-length difference list has a positive definite limit. Thus by the inverse Gram formula `||p_a||` is bounded by a fixed multiple of the largest absolute inner product with that list. The preceding bound and `||m_a||≤|δ_a|+||p_a||` show, absorbing the factor `O(M_t)||p_a||` on the left, that
```
||p_a|| ≤ ε_t|δ_a|+C''/t                 with ε_t→0.
```
Here each `δ_a→0`, since the centroid tends to zero. Therefore, uniformly over pairs,
```
t〈m_a,m_b〉 ≥ tδ_aδ_b − ε_t² |tδ_aδ_b| − o(1),       t〈m_a,m_b〉≤C'.         (2)
```
For the lower error use `|p_a·p_b|≤||p_a||||p_b||`; the mixed terms after multiplication by `t` are `O(ε_t(|δ_a|+|δ_b|))` and the final term is `O(1/t)`. The upper bound is another weighted average of the projected cross bound. For any same-sign pair, (2) implies that its nonnegative product `tδ_aδ_b` remains uniformly bounded.

### 5.1 Selection of bounded pair products

Partition the `r=k+1` scalars `sqrt(t)δ_a` into nonnegative and nonpositive groups of sizes `P,Q`, assigning zeros arbitrarily. Write their magnitudes as `a_i≥0` and `b_j≥0`, respectively. If a group is empty, keep all same-sign pairs; there are at least `binom(k,2)` and each product is nonnegative. If both are nonempty, keep every same-sign pair. Also keep each cross pair except those incident to a chosen *largest* magnitude of either sign group; in case of ties remove only the one chosen index per group. The number of kept pairs is
```
binom(P,2)+binom(Q,2)+(P−1)(Q−1)=binom(r−1,2)=binom(k,2).
```
All kept products are bounded. This holds for same-sign products by (2). For a kept cross pair, its absolute product `a_i b_j` is at most `sqrt[(a_i a_max)(b_j b_max)]`, because `a_i≤a_max` and `b_j≤b_max`; each term under the root is a same-sign product on distinct indices and is bounded.

The sum of the kept signed products is nonnegative. To see this, let `A` and `B` be the sums of the magnitudes other than the chosen maxima in the respective groups. The sum of all within-group products in the first group is
```
a_max A + (A²−Σ_{i≠max} a_i²)/2 ≥ A²/2
```
because `a_max A≥Σ_{i≠max} a_i²`. Likewise the second within-group sum is at least `B²/2`. The sum of the absolute products on the kept cross pairs is `AB`. Their combined signed sum is therefore at least `(A−B)²/2≥0`. The statement holds as written if either size is one; if a group is empty it follows directly.

By (2) on the kept pairs, the sum of their centroid exponents `t〈m_a,m_b〉` is bounded below by `−o(1)`, since the products are uniformly bounded. If one sign group is empty and more than `binom(k,2)` pairs were kept, discard any excess before applying this bound; their signed products were individually nonnegative and bounded.

### 5.2 From centroids to code energy

Write `h=binom(k,2)`. Give equal probability `1/h` to each kept block pair, and within that pair probability `α_i(t)α_j(t)` to each unordered pair of sites. This gives a joint probability `q_{ij}=α_i(t)α_j(t)/h`. Its largest weight is at most `1/(4h)+o(1)`, uniformly over the finitely many possible choices of kept block pairs, because the limiting block weights are at most one half. By (1), its weighted mean of the original cross inner products on each kept block pair is at least `〈m_a,m_b〉−o(1/t)` before multiplication by the block-pair probability. The lower bound on the sum of centroid exponents therefore gives `tΣq_{ij}〈x_i,x_j〉≥−o(1)`. Apply the weighted tangent inequality from §4 to these site pairs. Their unordered contribution is at least `4h−o(1)`; doubling proves `4k(k−1)` also in this case.

## 6. Matching upper construction

Put `g=n−k∈{1,2,3}` and split the ambient space orthogonally as
`R^k⊕R^g`. For real scale `t` large, choose the integer `b≥8` with
`b³≤t<(b+1)³` and put `a=1/b²`. The existence of the integer follows
from the Archimedean property and monotonicity of the positive cubes.
In particular `ta≥b` and `ta²≤8/b`.

For a unit vector `e` and an orthogonal vector `u`, define

```
S(e,u) = [(1-||u||²)e+2u]/(1+||u||²).
```

This is unit since `(1-P)²+4P=(1+P)²` for `P=||u||²`. Let
`e_1,...,e_k` be the first coordinate axes and `f_1,...,f_g` the extra
axes. Use the 2k points `S(±e_i,u)` with `u=-aΣ_j f_j`, and the g
singleton points `S(f_j,u_j)` with `u_j=-aΣ_{l≠j}f_l`. Put
`P=ga²` and `Q=(g−1)a²`. Direct dot products give:

| Distinct sites | Dot product |
|---|---|
| shifted sites on different axes | `4P/(1+P)²` |
| the two shifted sites on one axis | `[-(1−P)²+4P]/(1+P)²` |
| shifted site and singleton | `[-2a(1−Q)+4Q]/[(1+P)(1+Q)]` |
| two distinct singletons | `[-4a(1−Q)+4(g−2)a²]/(1+Q)²` |

For `0<a≤1/64`, both `P,Q≤a/16` since `g≤3`, and the
denominators are in [1,2]. In the same-axis case the numerator is
≤−1+6P≤−a; for the shifted/singleton case it is ≤−2a+a/8+a/4≤−a;
and for distinct singletons it is ≤−4a+a/4+a/4≤−a. Thus all three
nonleading classes have scaled dot product at most `−ta/2≤−b/2`.
Different shifted axes have scaled dot product between 0 and
`4gta²≤32g/b`. There are exactly `4k(k−1)` ordered pairs of the
latter type. Continuity of the exponential at zero and its vanishing
at negative infinity give the ordered energy limit `4k(k−1)`. The
construction uses no square roots or logarithms, and applies at every
sufficiently large real scale, not just a subsequence.

## Scope of this draft

This is the proposed mathematical proof, still awaiting external adversarial review and a full standalone Lean formalization. Independent finite scripts can test the scalar selection and construction arithmetic; they do not verify the real asymptotic argument. No claim about further parameter ranges is made.
