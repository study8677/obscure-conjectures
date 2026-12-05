# First exact reduction of the remaining order-144 spectrum

For the degree-15/16 spectrum \(0^1,2^5,12^{43},18^{95}\), this
checkpoint treats one basis slice only: no low-degree basis row
and first and second pair products both \(-7\).
Of 180,870 generated bases, 69,125 fail the mandatory-multiplicity
projection test and another 554 fail the discriminant-capacity
test. The 111,191 retained bases in this slice are not graph
witnesses. Other basis slices are not covered here.

The [proof](PROOF.md) gives the five-copy and cross-degree
constraints and explains the exact screens. Run **bash replay.sh**
with C++17, Python 3.9+, zstd and standard shell utilities to
regenerate the slice and check both index ledgers.
The accelerated generator output also matched the corresponding
slice of the original integer generator byte-for-byte.
