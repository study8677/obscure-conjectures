# Zero-low-diagonal rank-two spectra at order 210

In each surviving rank-two candidate let
(B=(L-bI)(L-cI)-(bc/210)J), a positive multiple
(S E_a) of the projector onto the smallest positive
Laplacian eigenspace. It has low diagonal zero; every low
therefore has zero Gram vector. The high diagonal is N,
and the number of highs is M. The two cases have
((a,b,c;S,N,M)=(2,30,42;1120,14,160)) and
((8,35,48;1080,16,135)), respectively.

For every fixed high row the high products x sum to
zero ((Bmathbf1=0)) and their squares sum to SN
((B^2=SB)). An off-diagonal high nonedge requires
(xge-bc/210), since its common-neighbor count is
(x+bc/210). The total neighbor deficit at a high is
aN, with every neighbor costing (N-B_{ij}ge0).

## Degrees 33/40

A high product x<−6 forces an edge with cost at least 21,
so the deficit 28 permits at most one such row entry.
All entries have (|x|le14). On [−6,14],
(x^2le 8x+84); for the one possible exceptional
entry the excess (x^2-8x-84) is at most 224.
Summing and using the zero first moment gives
(sum x^2le160cdot84+224=13664<1120cdot14).
The projector cannot exist.

## Degrees 44/46

All high Gram vectors lie on the squared-radius-16 circle,
span rank two and have integral mutual products. Choose any
two independent vectors in the graph, with product t∈
{−15,…,15}. The products (x,y) of any high vector with
this basis are integers in [−16,16] and obey
[
16(x^2+y^2)-2txy=16(16^2-t^2).
]
These coordinates determine the vector and the product
between any two candidate vectors through the exact inverse
of the basis Gram matrix. Enumerate cliques of candidates
under integrality of this mutual product, including the two
basis points. The checker explicitly verifies the resulting
support cases over all t.

For every profile type its multiplicity is at most 45:
in any row (sum (1+x/8)^2=405) from the first and
second moments, and each occurrence of the row's own
profile contributes 9. If a second occurring profile has
product x<−8 with a given one, every pair between those
profiles must be an edge. Then the deficit 128 bounds
the multiplicity of either by (lfloor128/(16-x)floor).
For each support solve the exact linear equations for total
count 135, two first moments zero, and the three second
moments (1080cdot16,1080t,1080cdot16).
The replay reduces them by rational row operations and
exhausts the positive integer free multiplicities under
the above finite caps. There is exactly one resulting
profile Gram matrix: three equally populated profiles,
each 45, with off-diagonal product −8, and diagonal 16.

Write its three Gram vectors A, B, C. They sum to zero
and span a plane. At a high of type A the eigenvector
identity (LB=8B) says that the sum of neighbor Gram
vectors is (38A). Let the high counts by type be
(n_A,n_B,n_C); low vectors are zero. Comparing the
two independent coefficients gives (n_B=n_C=t_0)
and (n_A=38+t_0). Since the total degree is 46,
(38+3t_0le46), so (38le n_Ale40).
But two nonadjacent vertices in this group of 45 would
share at least (2cdot38-43=33) high neighbors in
their own group, while the common-neighbor count of
such a nonedge is (16+8=24). Thus the group must
be a clique, requiring degree 44 within the group.
This contradicts (n_Ale40).
