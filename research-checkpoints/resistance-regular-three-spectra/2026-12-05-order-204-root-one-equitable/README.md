# The order-204 root-one candidate must have an equitable degree partition

For degree set 14/15 and spectrum \(0^1,1^9,12^{59},17^{135}\),
each high vertex must meet exactly four lows, and each low exactly
13 highs. Thus the low induced graph is a perfect matching, and
the high induced graph is 11-regular. This uses the
[previous exclusion of zero low neighbors](../2026-12-05-order-204-root-one-no-k0/)
and excludes two low neighbors in the [new proof](PROOF.md).

Run `bash replay.sh` with C++17, Python 3 and standard shell tools
to check the exact structural and exceptional root-slice witnesses.
This is not yet an exclusion of the spectrum.
