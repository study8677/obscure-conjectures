# Order 192: exclude the degree 33/34, root-4 rank-four spectrum

This checkpoint excludes degrees 33 and 34 (36 and 156 vertices) with
positive Laplacian eigenvalues 4, 28, 36 of multiplicities 4, 32, 155.
It is distinct from the degree-33/34 candidate with smallest positive root 8
and does not resolve the existence problem.

Run `bash replay.sh` in the complete repository checkout. The script checks
archive and per-chunk digests, regenerates all 53,942 Gram basis candidates,
and checks every cap certificate. It then verifies exact contradictions for
all 19,920 retained cases (15,040 F and 4,880 N, no OPEN). Tools needed:
Python 3, a C++17 compiler, zstd, tar and sha256sum. No LP solver is needed
by the verifier; it uses only the existing [exact code](../2026-12-05-order-192-first).
