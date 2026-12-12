# Independent fixtures

- `budget.txt`: all 81 solutions of the integer site-count equation at gap 16, the earlier-gap range after regular deletion, and the excess partitions/compositions at all-singular ranks 5, 6, 7 and 8.
- `upper.txt`: exact rational unit-norm, count, and pair-score envelope checks for (k=3,4,7,13), three integer height parameters per (k), and three scales per height. This checks the rational construction, not the analytic exponential limit.
- `d16_sole_coarse_frontier.json`: arithmetic enumeration of the necessary ((h,a,b,q)) tuple with (10le hle12), under the separately proved profile exclusions. It does not check geometric realizability or those exclusions.
- `d16_plane_pair_roles.json`: 60 cases of finite retained-label complement and count bookkeeping, for either history/retained split and raw counts 0 through 2. It does not certify the physical merge, orthogonality, or the continuous limiting argument.

`scripts/verify_fixtures.sh` rechecks each artifact and its checksum. The unbounded geometric statements are verified independently by the Lean kernel, not by these finite checks.

- `small_height_profiles.json`: all 27 admissible integer height-seven, eight and nine profiles and their elimination by separately proved cuts. This checks label arithmetic, not the geometry of the cuts.
