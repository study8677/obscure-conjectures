# Exact Gram generation with projected prefix ranges

The [proof](PROOF.md) shows why each coordinate can be restricted to
an exact integer interval, without dropping any accepted profile or
changing the order of the surviving rows. The transformer enables
this only for the 192-vertex rank-five case. An optional
`--pair-ranges` flag adds local second-pairing bounds for disjoint
workers; indexes are local to a bounded invocation. This checkpoint
does not itself exclude any additional spectra or whole partitions.

[Lean](GramProjectionInterval.lean) proves the scalar integer interval
test and recursively audits every emitted declaration. The independent
Python check covers 10,989 integer quadratic fixtures and 2,048
rational Gram projection identities. Generator tests compare the
first 16,000 original records for each of the five open partitions
(80,000 records) against their frozen SHA-256 digests. Two original runs and the final guarded build matched each fixture.
Improvement in generator CPU time was 2.06–4.87×
(original two-run mean divided by one guarded run);
this is not a speed claim for the whole search pipeline.

Run `bash replay.sh` from a complete checkout with C++17, Python 3.8
or newer and Lean 4.36.0. It rebuilds the original and optimized
generators, checks their bounded output digests, and replays the
independent exact-arithmetic checks. Timing will vary by machine.
