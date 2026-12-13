# Verification and certificates

With Lean 4.36.0 and Python 3:

    python3 scripts/verify_lean.py
    python3 scripts/check_formal_dyadic_upper.py
    python3 scripts/selftest_source_pack.py
    sha256sum -c certificates/SHA256SUMS

- The first command materializes the exact source archive, verifies SHA-256
  pins, checks the import closure and forbidden source shortcuts, then
  compiles all 101 modules with warnings as errors in an empty directory.
  The recursive audit permits only **propext**, **Classical.choice** and
  **Quot.sound**; the [cold-build log](certificates/lean-audit.txt) records
  2,767 declarations in 100 declaring modules plus the audit root.
  The optional argument **--preflight-only** checks pins, toolchain and
  closure without compiling or auditing the declarations.
- The second command checks exact rational pair bounds and finite aggregate
  surrogates on 485 eligible scales (including 180 at the explicit
  threshold), 1,365 inactive-class checks, 119 integer cube/power
  inequalities and 65 exponential-coefficient/power inequalities.
  It does not compute the real exponential, prove the asymptotic theorem,
  or test a lower convergence rate. Compare the output to the
  [finite replay certificate](certificates/finite-dyadic-replay.json).
- The third command checks that the archive reader rejects a damaged part,
  a wrong aggregate digest and a wrong source digest in temporary copies.
  It does not compile Lean. See [the log](certificates/source-pack-selftest.txt).
- The final command checks recorded artifact bytes, not the theorem.
  Lean's exact source pins are listed separately in LEAN_SOURCES.sha256.

The readable files in lean/ are copies of their exact archived source bytes.
No Mathlib or cached Lean objects are part of the published package.
