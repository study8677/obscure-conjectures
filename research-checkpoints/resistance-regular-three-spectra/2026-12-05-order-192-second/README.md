# Order 192: two more rank-four spectra excluded

This is a continuation of the [first order-192 checkpoint](../2026-12-05-order-192-first).
The order-192 count is now **37 of 47 excluded**, not a complete
order exclusion.

* Degrees 18/22, roots 1,16,24: 6,204 Gram bases; 1,829
  capped projection exclusions; 4,375 remaining bases with exact
  frame/neighborhood certificates.
* Degrees 20/22, roots 3,16,24: 6,425 Gram bases; 1,708
  capped projection exclusions; 4,717 remaining bases with exact
  frame/neighborhood certificates.

Run `bash replay.sh` in a checkout with the preceding checkpoint
present. It uses Bash, C++17, Python 3 with SymPy, GNU tar/coreutils
and zstd, expands the split archive in a temporary directory, and
checks every Gram input row. This is a finite computational
exclusion, not a formal release.
