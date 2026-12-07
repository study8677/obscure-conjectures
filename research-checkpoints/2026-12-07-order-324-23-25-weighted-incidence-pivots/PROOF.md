# Weighted incidence test after eliminating the larger side

Consider an ordinary bipartite host with smaller side a≤8. Every opposite degree e is at most eight, so the opposite diagonal block of the signless Laplacian minus nine times identity is strictly negative. Eliminate it. Each opposite site contributes the positive rank-one term with its neighbor indicator as vector and weight 1/(9−e) to the smaller-side form, whose original diagonal is degree minus nine.

If the number j of sites of degree above nine equals the proposed positive mode count p, their positive block H can be eliminated from that form and the result is negative semidefinite. We check j=p=1 or j=p=2 only. Sum the retained coordinates, one for each other small site. For an opposite site of degree e, let A be its binary subset of the j positive sites. It contributes weight w times (e−|A|) squared to the summed low-side form B, and weight w times (e−|A|) times A to the cross vector C. It contributes w times the outer product of A to H. Its original positive diagonals d_i−9 are added to H. Thus the summed low-side diagonal after elimination must satisfy
$$
B-[9(a-j)-(N-D)] \le C^T H^{-1} C ,
$$
where D is the total degree of the positive sites. The matrix H is positive definite. For j=1 or j=2 the checker compares on the integer-scaled determinant exactly; the weight denominators divide 840.

For the given exact degree histograms, enumerate all counts of each opposite degree e with each positive-neighbor mask A. Require compatibility with the weighted edge restrictions, the assigned degree totals of the positive sites, and basic capacity for the remaining neighbors. Previously assigned leaves are incorporated: a reserved degree-one leaf attached to a positive site adds only to that positive diagonal; the other reserved leaves add only to B. They contribute no cross term. For j=1 this is a choice of how many sites of each degree meet one positive site. For j=2, each opposite degree has four mask counts, and degree-one counts are determined at the end by the remaining positive-site demands. No host is excluded if a necessary distribution passes, even though many such distributions need not come from a real host. Each failing profile exhausts its prior degree histogram search with the additional exact test.

The pinned verifier checks the exact remaining census, or replay the input from the earlier checkpoint with the optional flag.
