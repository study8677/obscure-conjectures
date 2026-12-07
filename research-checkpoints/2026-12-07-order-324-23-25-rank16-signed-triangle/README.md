# Order 324, degrees 23/25: rank-16 cap of 64

Any ordinary nonbipartite rank-16 high component in this spectral row has at most 64 highs. This does not exclude the whole row.

- [Proof](PROOF.md)
- [Python replay](scripts/check.py) and [certificate](certificates/python.txt)
- [Lean replay](lean/RankSixteenSignedArithmetic.lean) and [axiom transcript](certificates/lean.txt)

Run `bash replay.sh` using Python 3 and Lean 4.36.0. Python and Lean `#eval` independently replay the finite sorted-degree enumeration. The Lean file separately proves the small arithmetic bounds by the kernel and audits all its declarations. The enumerated row minima and structural arguments are not kernel-formalized here.
