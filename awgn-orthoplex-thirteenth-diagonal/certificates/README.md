# Finite fixture scope

Run bash scripts/verify_fixtures.sh. The replay compares the four deterministic files against exact calculations and checks the recorded SHA-256 digests.

- budget.txt covers the 56 possible nonnegative site-count label triples and the four ordered positive partitions of a three-site excess. It does not test geometric feasibility.
- upper.txt uses 36 rational fixture scales and configurations for the stereographic upper construction, with 13,257 exact unordered-pair bound checks.
- triple_projection_obstruction.txt uses eight exact scales to illustrate why a normalized projection of a member of a singular triple does not inherit the termwise singleton comparison. It is not a counterexample to the AWGN conjecture.
- residual_census.txt enumerates the 21 raw height/label triples from the rank-six closing callback. It checks 15 after its shape constraints and no surviving triple after the listed case exclusions. It does not check the geometric exclusions.

The finite fixture passes do not establish the all-parameter theorem.
