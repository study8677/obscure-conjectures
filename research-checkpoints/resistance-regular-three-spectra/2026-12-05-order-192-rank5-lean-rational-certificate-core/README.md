# Lean 4 core of the exact linear-certificate checker

This standalone file proves the weighted linear-row identity
and the sign rule for a mixed equality/inequality contradiction:
equality multipliers can be signed, inequality multipliers must
be nonnegative, and a nonnegative combined coefficient vector
cannot evaluate to a negative combined right-hand side on
nonnegative variables. It also proves the contradiction rule
used when a compact certificate supplies a separate exact lower
bound for the combined linear form. These are the algebraic
rules used in the order-192 rational certificate pipeline.

The statements are over integer rows and variables. A rational
instance can be cleared to integers before applying the rules.
This file does not parse the published certificate data, verify
every order-192 LP, or formalize a spectrum or conjecture.

Run `bash replay.sh` with Lean 4.36.0 and Python 3. It checks the
file with warnings treated as errors, no Mathlib, and recursively
audits all locally generated declarations. The independent Python
script generates 1,000 exact certificate fixtures, checks two
invalid variants of each, and checks the weighted evaluation
identity on exact rational test vectors.
