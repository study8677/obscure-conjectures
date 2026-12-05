# Order 187: partial exclusion for the remaining rank-eight spectrum

The only spectrum still surviving at order 187 has degrees 14 and 15
and positive Laplacian eigenvalues 2, 11 and 17 with multiplicities
8, 43 and 135. The following results do not rule out that spectrum:

* Exact integer certificates exclude all 4,232 projected configurations
  with at most three distinct low-degree Gram vectors. A possible graph
  therefore has at least four such vectors.
* Exact one-anchor bounds restrict a high vector's multiplicity to
  5 through 19 and a low vector's multiplicity to 1 through 12.
* The high-induced graph has least adjacency eigenvalue at least -2.
  Its nonexceptional components are ordinary line graphs, with bipartite
  base or base order at most 12. The proof uses the smallest nonzero
  eigenvalue of the positive semidefinite shift to exclude cocktail
  attachments. See [the reduction](ORDER_187_REDUCTION.md).

Run `bash replay.sh` here with Python 3, GNU coreutils and zstd.
It reuses the integer verifier from the preceding checkpoint in the
same branch and checks every projected certificate, including its
case parameters. The line-graph reduction is a mathematical argument
in the linked note, not part of the script or a Lean formalization.
