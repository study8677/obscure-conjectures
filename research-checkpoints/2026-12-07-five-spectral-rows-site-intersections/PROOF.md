# A common-neighbor restriction in five resistance-regular spectral rows

## Statement and assumptions

Take a connected graph in one of the following rows. The two degrees are (ell,h), the positive Laplacian roots are (x,y,M), and (Q=MI-L). The high-component setup is the one used in the [component bounds](../2026-12-07-order-324-23-25-component-caps/PROOF.md). In each case the positive spectrum of Q is (9,S,M) with (S=M-x), and the (M)-eigenspace is one-dimensional. No particular multiplicity for the middle two eigenvalues is needed.

| Order | Degrees | Positive Laplacian roots | Squared low norm |
|---:|:---|:---|---:|
| 324 | 23,25 | 4,18,27 | 4 |
| 324 | 31,34 | 3,27,36 | 5 |
| 324 | 41,43 | 4,36,45 | 4 |
| 325 | 32,33 | 5,26,35 | 3 |
| 325 | 36,37 | 5,30,39 | 3 |

In an ordinary bipartite base, choose two sites on the same side. In an ordinary nonbipartite base, choose any two sites. Their effective degrees a,b are their numbers of neighbors outside the pair. Then:

- If either effective degree is at least ten, the two sites have at most one common neighbor.
- If both effective degrees are nine, their outside neighborhoods are either identical or have intersection at most one.
- No such site pair has more than nine common neighbors. Nine common neighbors are possible only when both effective degrees are nine.

The result concerns ordinary line-graph components, not petals or exceptional components, and does not exclude any entire row by itself.

## Low and high common-neighbor budgets

Let (d=M-ell) be the squared low norm. Let (F) be the Gram frame on the full span, and let (P) be the full Gram sum divided by (M). Then (P) spans the (M)-eigenspace, pairs to one with every graph vertex, and its coordinates at the two sites agree (constant within one bipartite side, or all halves in a nonbipartite incidence span).

The PSD matrix (Q^2-9Q) has diagonal (K=d^2+ell-9d) at any low. Its mixed entry at distinct low vertices is their number of common graph neighbors plus ((2d-9)A), where (A) is their adjacency bit. Thus their common-neighbor count is at most (K+(9-2d)A). At a high the diagonal is (h-14); a pair of adjacent highs has mixed entry equal to its common-neighbor count minus five. Their common-neighbor count is at most (h-9). The graph highs incident to any single base site form a clique, so the base degree is at most (h-7).

For the contrast (X=e_i-e_j), when the sites have (c≥2) common base neighbors each low has contrast dot in ({0,1,-1}) by comparing the two edge bits at any common neighbor. A positive low is adjacent to all (c) highs incident to i along the common-neighbor edges, and a negative low to all (c) corresponding highs incident to j. Fix two of those common highs on one side of the contrast. They already share at least (d_i-2) highs in the site's clique and share every low of the corresponding sign. Thus that sign group's size is at most (h-7-d_i). If the sites are adjacent, the actual base degrees are (a+1,b+1), otherwise (a,b); the enumeration applies the bound to the actual degrees.

For a sign group of size n and e internal low edges, any pair of its lows already has c common highs. Its number of common group lows is at most (K-c+(9-2d)A). Double counting wedges and using Cauchy–Schwarz on its group degree sequence gives
[
  (2e)^2 le (K-c)n^2(n-1)+(10-2d)n(2e).
]
This also holds for n=0 or n=1. The sum of the c common highs has squared norm (c(c+1)), because they form a clique, and pairs to (nc) with the sum of the n lows. Since the squared norm of that low sum is (dn+2e), another Cauchy–Schwarz inequality gives
[
  n^2c le (c+1)(dn+2e).
]
Either inequality is necessary, even if (K-c) is negative. The finite check keeps (u(c,n)), the maximum possible (2e) allowed by both inequalities and (0≤e≤inom n2); if none exists, it excludes that cardinality.

## Exact second moment and mixed terms

Orient the sites so there are (s≥t) positive and negative lows respectively. Pairing (X) with the total Gram sum gives (b=a+s-t). Let (H) be the high-only frame. Then (HX) has site entries (a,-b) and a ±1 entry on the symmetric difference of the two outside neighborhoods. Hence its squared norm is (a^2+b^2+a+b-2c), and the full first moment (X^TFX) equals (a+b+s+t).

A signed mixed term (L_w=operatorname{sign}(w)langle HX,w
angle) is a signed difference of sums of high-edge bits, bounded for a positive low by (2c-b≤L_w≤min(a,J)) and for a negative low by (2c-a≤L_w≤min(b,J)). Here (J) is an upper bound on the number of incident highs a low can touch at any single site. To obtain it, let D be a graph vertex degree, let q be its number of high neighbors and T its triangle count. The diagonal of (L^3) is (D^3+2D^2+ell D+(h-ell)q-2T). Substitute (D=ell) into the identity ((L-xI)(L-yI)(L-MI)=-(xyM/N){f J}) coming from the connected Laplacian spectrum, where (N) is the graph order and ({f J}) the all-ones matrix. Use (q≤ell) and the fact that the selected incident highs form a clique. The resulting J values, in table order, are 12,19,30,23,27. These bounds count only edges at the selected root site and are thus valid even for adjacent base sites by ignoring their mutual edge.

The frame on (P^perp) has only eigenvalues 9 and S, so (Xperp P) yields (|FX|^2=(9+S)(a+b+s+t)-18S). In the expansion of (|HX+sum_woperatorname{sign}(w)w|^2), same-sign low edges add (2(e_++e_-)) and opposite-sign low edges subtract twice their number. Put (f(z)=(z-9)(z-S)) and (B=f(a)+f(b)+a+b-2c-(9+S-d)(s+t)). Subtracting the exact frame expression gives zero. Necessary interval endpoints for this difference are
[
egin{split}
 B+2[s(2c-b)+t(2c-a)]-2st &quad	ext{(lower)},\
 B+2[smin(a,J)+tmin(b,J)]+u(c,s)+u(c,t)&quad	ext{(upper)}.
end{split}
]
The lower endpoint discards the nonnegative same-sign contributions and bounds the number of opposite-sign edges by st. The upper endpoint discards the nonpositive opposite-sign contribution.

## Reproducible finite check

For adjacency flags zero and one, loop over effective degrees from c to (h-7-	ext{flag}), (2≤c), and sign counts satisfying the displayed bounds and (b=a+s-t). The interval must contain zero. The Python replay directly enumerates the possible same-sign edge counts. The Lean replay finds the upper quadratic root, rounds down to an even nonnegative integer (also at most (n(n-1))), and checks both inequalities. If that candidate is below the interval's lower root then every smaller candidate also fails the quadratic. If it fails the second inequality, smaller candidates fail it as well. Both replays exclude every combination violating the three claims. No parity assumption is used in the certificate, even in the degree-31/34 row.
