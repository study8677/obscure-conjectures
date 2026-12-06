# Second batch of exact Gram-base exclusions
The [modular checkpoint](../2026-12-06-order-315-39-40-a8-modular-prescreen/PROOF.md) yields 37,500 ordered bases at order 315, degrees 39/40, least root 8. The [preceding batch](../2026-12-06-order-315-39-40-a8-first-512/PROOF.md) excludes the first 512 bases. This packet excludes the subsequent 1,024 entries in that same ordered stream. Positions in the stream are not the numerical IDs of bases before modular filtering.

The verifier applies the same integer moment and neighborhood certificates as the first batch. This version computes possible pairings on demand rather than storing an eagerly filled matrix; it applies the same exact tests to each requested entry. Floating-point optimization is not required for replay. The ordered stream is hash-checked, and the verification output must match the recorded exclusion and node counts.

There are now 1,536 exact exclusions among the 37,500 bases, with 35,964 remaining. This does not exclude the full spectral row.
