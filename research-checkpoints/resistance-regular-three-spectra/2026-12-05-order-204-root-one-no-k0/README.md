# A local obstruction in the order-204 root-one spectrum

In a graph with degree set 14/15 and Laplacian spectrum
\(0^1,1^9,12^{59},17^{135}\), every degree-15 vertex must
have at least two degree-14 neighbors. The [proof](PROOF.md)
excludes zero in generalized line components, then applies
an exact local test in every eligible exceptional root slice.

Run `bash replay.sh` with C++17, Python 3 and standard shell
tools. The [certificate](certificates/EXCEPTIONAL.txt) records
the seven orbit tests. This is a partial restriction:
it does not exclude the full spectrum or order 204.
