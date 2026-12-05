# Integral dual moments and color capacity

The setting and Gram normalization are those of the last order-192
spectral case: the vertex vectors span dimension five, sum to zero,
have squared norms 4 or 8 with multiplicities 84 and 108, and have
frame operator (240I). Pairings are integers. A dual vector (w)
integral on the actual vertex lattice gives an integral Laplacian
4-eigenvector (phi_y=langle w,v_yangle). Write (q=|w|^2).
Then
[
 sum_yphi_y=0,qquad M:=sum_yphi_y^2=240q .
]
In particular (M) is an even integer: (phi_y^2equivphi_ypmod2).
We only use (q<61/60), so all entries have magnitude at most two.

## Nonunit directions

If a low row (v_x) has (phi_x=2epsilon) with (epsilon=pm1),
then (|v_x-2epsilon w|^2=4(q-1)). For any vertex (y),
[
 |langle v_x,v_yangle-2epsilonphi_y|
 lesqrt{32(q-1)}<1 ,
]
where Cauchy–Schwarz applies since the first identity forces (qge1).
The expression inside the absolute value is an integer, so it is
zero on every (v_y). The rows span, hence (v_x=2epsilon w) and
(q=1). Therefore when (q
e1) there are no low entries of magnitude
two. By the [conditional short-dual cutoff](../2026-12-05-order-192-dual-cutoff-one)
there are then no entries of magnitude two at all. The populations of
(-1,0,1) are exactly (M/2,192-M,M/2), respectively.

## Unit directions

For (q=1), the absence of all low extrema would again imply no
entries of magnitude two, contradicting (M=240>192).
By changing the sign of (phi), take one low extremum (x) of
value (+2). As above (v_x=2w). If (phi_y=-2), then the
pairing (langle v_x,v_yangle=-4) forces adjacency: on distinct
nonadjacent rows the pairing is common-neighbor count minus 2.
At (x), the eigenvector equation gives
(sum_{ysim x}phi_y=2(21-4)=34); the deficit from all 21
neighbors being (+2) is eight. Each (-2) neighbor uses four
of this deficit, so there are at most two (-2) vertices total.
But for a (-2) vertex of degree (d), its (t) neighbors of
value (-2) give
(2(d-4)=sum_{ysim x'}(-phi_y)le d+t).
Thus (tge d-8ge13), which would require at least 14 such vertices.
There are no negative extrema.

Writing (a) for the number of (+2) vertices, the populations
at (+1,-1,0) are (120-3a,120-a,3a-48). Nonnegativity gives
(16le ale40). At least one (+2) vertex is low. After sign
normalization these are the only possible count patterns.

## Exact capacity test

For each integral covering group and each short dual vector integral
on that group, the program tests the necessary population patterns.
Each profile contributes its known mandatory basis occurrence and
at most its previously established number of additional occurrences.
For a value category with required total (t), let (l,h) be its
mandatory low/high counts, and (L,H) their additional capacities.
The actual low count lies in
[
 [max(l,t-h-H),min(l+L,t-h)].
]
If the case is a unit direction, tighten the (+2) category's lower
endpoint to at least one. Empty intervals, an unsupported mandatory
profile, or exclusion of 84 from the interval sum rule out the
pattern. These are only necessary tests: a remaining pattern is not
a feasibility certificate. Both signs of unit direction and every
integer (a) in (16,ldots,40) are checked. An integral direction
with no remaining pattern excludes its group. Covering all groups
excludes the basis by the existing integral-covering argument.
