# Prime-order obstruction for three positive Laplacian eigenvalues

[PROOF.md](PROOF.md) proves that a connected resistance-regular graph
with prime vertex count and exactly three distinct positive Laplacian
eigenvalues is regular. In particular, order 193 is excluded without
a graph search. The composite-order existence problem stays open;
this does not close order 192 or address the separate Conjecture 7.6.

`PrimeOrderCore.lean` proves the modular reduction and final integer
inequality, assuming the stated spectral identities and prime
divisibility property. It is not a full graph-theoretic formalization.
It uses pure Lean 4.36.0, warnings as errors, and a recursive audit of all
42 locally generated declarations. The independent Python script checks
1,113,775 integer identities/inequalities at odd orders 5 to 301 and
141,798 modular candidates in the 60 prime orders in that range.

Run `bash replay.sh` with Lean 4.36.0 and Python 3.8 or newer. This
is a progress checkpoint; independent Codex review is not claimed.
