# Verification certificates

- [verification.txt](verification.txt) is the combined output of a clean run of the [reproduction command](../verify.sh) with CUT_DEPTH=17. All Lean modules were built into a fresh temporary directory with warnings as errors; the declaration counts are from recursive kernel-axiom checks.
- [SHA256SUMS](SHA256SUMS) pins the source, scripts, proof, and clean-run output. From the result directory, use sha256sum -c certificates/SHA256SUMS to check the manifest.

The independent finite checks do not replace the all-size Lean proof. Independent Codex CLI review is pending; none of the files in this directory represents a reviewer verdict.
