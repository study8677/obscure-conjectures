# Degree 29/30 at order 192: first 40,000 exact surviving-basis exclusions

Partial computational coverage only. For degrees 29 and 30 (112 and 80
vertices) and positive roots 4, 24, 32 with multiplicity four at 4, the
exact Gram generator yields 491,672 bases. The exact directional-cap
filter rejects 191,531, leaving 300,141. This checkpoint excludes 40,000
of those survivors, at zero-based intervals [0,20,000) and
[40,000,60,000) in the regenerated filtered ordering. It does **not**
exclude the whole spectrum or increase the overall lower bound.

Run `bash replay.sh` in the full repository checkout. Requires
Python 3, a C++17 compiler, zstd, tar and sha256sum, not the numerical
LP solver. The replay re-generates all bases, verifies every cap
decision, then extracts exactly the two specified ranges and verifies
each certificate. It rejects OPEN cases.

## Compact exact certificates

Ordinary frame-only rows keep their original rational Farkas
certificates in scaled integer form. For a neighborhood certificate,
the checker stores only integer multipliers for equality rows.
Combining those equalities yields a necessary scalar equality
`c·u=b`. It suffices to show that the exact minimum of `c·u`
over the cap inequalities and nonnegative orthant is bigger than
`b`, or that those inequalities alone are inconsistent.

The [existing linear system](../2026-12-05-order-192-first) separates
those inequalities by vector profile. Each profile has one population
variable x and a separate y variable for each selected neighborhood.
All variables have independent upper bounds; the only coupling in
the inequality system is a bound of the form x−y≤h or y−x≤h within
a profile. The verifier parses and checks this syntax. For fixed x,
the minimizing y is its allowed lower or upper endpoint, according
to the sign of the coefficient. The resulting objective is piecewise
linear in x. The checker evaluates the endpoints of its feasible
interval and all changes between the constant and affine bounds.
Summing the exact minima over the independent blocks and isolated
variables gives the minimum over the full inequality system.
All operations use arbitrary-size integers. The larger original
Farkas record is not needed to replay the compact witness.

The replay also compares the block minimizer against direct exhaustive
search in 1,000 small fixed-seed integer-cap examples. This is a test of
the verifier implementation, not coverage of extra spectral candidates.
