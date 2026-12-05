# Correction: lower conjugate-root projector sign

The earlier arithmetic enumerators both reversed the nonnegativity
test for the spectral projector at the smaller of a conjugate pair
of non-integral Laplacian eigenvalues. Agreement of those two
earlier programs therefore did **not** validate this shared test.
Any previously asserted consecutive lower bound based on their
unrepaired output is withdrawn pending revalidation.

[The correction](PROOF.md) gives the exact denominator sign.
Independent enumeration by eigenvalue multiplicities and by degree
counts now agrees on the corrected [192–203 candidate
list](CANDIDATES.txt). Among those orders:

| Vertices | Necessary spectra |
|---:|---:|
| 192 | 47 |
| 193 | 0 |
| 194 | 24 |
| 195 | 9 |
| 196 | 10 |
| 197 | 0 |
| 198 | 21 |
| 199 | 0 |
| 200 | 17 |
| 201 | 0 |
| 202 | 16 |
| 203 | 0 |

All 24 spectra at order 194 are quadratic-type candidates, not
constructions of graphs. Earlier orders also gain candidates (for
example 122), and are being rechecked. The corrected order-192
list is still the same 47 integral spectra. In particular the
separate rank-five, integral-spectrum basis certificates are
unchanged, as is the independent prime-order argument.

Run `bash replay.sh` using Lean 4.36.0, Python 3.8 or newer and
a C++17 compiler with 128-bit integer support. It checks the
Lean sign lemma and audits all generated declarations, runs a
pure-integer sign checker and the exact P4 regression fixture,
then compares the two corrected enumerations and the attached
candidate list. The patch also drops the degree-spread screen
and allows minimum degree two, so neither of those stronger
restrictions is needed for this replay.
