# Order 200: degree-21/22 rank-four spectrum excluded

The candidate spectrum is \(0^1,5^4,15^{44},24^{151}\), with 96
degree-21 vertices and 104 of degree 22. The integral Gram matrix
\(B=5(L-15I)(L-24I)-9J=950E_5\) has low and high squared
norms 6 and 31. Common-neighbor counts give product floors -24,
-29, -34 for low, mixed, high pairs, and every product is 1 modulo 5.

In determinant-weighted basis sampling, the expected number of low
rows is \(96\cdot6/950\). Thus the weight of all-high bases is at
least \(950^3(950-576)\), giving the integer cutoff 69,737 after
division by \(\binom{104}{4}\). Choose a maximum determinant all-high
basis and apply the [canonical Gram enumeration and
capacity bounds](../2026-12-05-order-198-rank-six-last-one-low/PROOF.md)
with these parameters. The exact capped-projection certificates
reduce the 929 bases to 339. The remaining 339 all have checked
integer projection, moment or neighborhood contradictions.

Run `bash replay.sh` with C++17, Python 3, zstd and standard shell
tools. The verifier does not run numerical optimization.
