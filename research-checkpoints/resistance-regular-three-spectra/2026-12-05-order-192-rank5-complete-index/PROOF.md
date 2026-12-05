# Coverage of the final rank-five order-192 spectrum

For degrees 21 and 22, counts 84 and 108, and positive
eigenvalues 4,16,24 with multiplicity five at 4, the rank-five
integer Gram matrix is
[
B=240E_4=L^2-40L+384(I-J/192).
]
Its diagonal entries are 4 at the low rows and 8 at the high
rows. For distinct vertices the entry is their number of
common neighbors minus 2, plus ((40-d_u-d_v)) when adjacent.
Thus the low/low, low/high, and high/high lower bounds are
−4, −5, and −6, respectively. Gram row vectors satisfy
(sum_i v_i v_i^{mathsf T}=240I_5).

The high rows have squared energy (108cdot8=864).
Each eigenvalue of their contribution is at most 240, so they
span at least dimension four. A rank-five basis with at most
one low row exists. Choose a maximum-volume basis among all
such bases and let the cut be its number of low rows.
Cauchy–Schwarz is strict on any pair of distinct basis vectors.
Order the low row first when present. The first off-diagonal
pairing is therefore an integer in ([-6,7]) for cut zero
or in ([-5,5]) for cut one. This yields the 25 disjoint
generator partitions listed in `PARTITIONS.tsv`.

The maximum-volume bound is compatible with the stated
generator. Replacing any basis row by a high row preserves
admissibility, hence each high row has every basis coefficient
bounded by one in absolute value. With cut zero any low row may
also replace any basis row; with cut one a low row may replace
the existing low basis row, giving the bound on that coordinate.
These are precisely the component bounds for basis mode 2.

For completeness, the determinant bound follows from
Cauchy–Binet and the frame identity. If (H) is the high
contribution, its normalized eigenvalues (lambda_i) in
(H/240) lie between zero and one and sum to (864/240).
The sum of the Gram determinants of all five-high bases and all
four-high, one-low bases, counting dependent subsets with zero
weight, divided by (240^5), is
[
prod_ilambda_i+
sum_j(1-lambda_j)prod_{i
e j}lambda_i .
]
This follows by expanding
(det(tH+s(240I-H))) and retaining the (t^5)
and (t^4s) terms. It is the probability of at least four
successes among five independent Bernoulli variables with
probabilities (lambda_i). Their expected sum is at most
(3+2Pr(	ext{at least four})); hence the weight is at least
((864/240-3)/2). The maximum admissible basis determinant is
at least this total determinant weight divided by
(inom{108}{5}+84inom{108}{4}), which is the generator's
lower bound after taking the ceiling. This argument is independent
of the finite exclusions for the 25 cases.
