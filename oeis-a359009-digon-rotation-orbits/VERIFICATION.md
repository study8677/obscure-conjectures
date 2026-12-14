# Verification

Use the pinned Lean 4.36.0 toolchain and Python 3. The following
commands run from this directory:

    python3 scripts/unpack_sources.py
    python3 scripts/check_geometry_and_labels.py

The first command verifies the SHA-256 of every archive part and
every Lean source, checks the two displayed Lean files against
the build inputs, and compiles the 57-module import closure from
an empty object directory with warnings as errors. Set LEAN_BIN
to the exact executable if necessary. No Mathlib is required.
The [audit driver](lean/AuditA359009Orbits.lean) inspects all
1,906 project declarations (including private ones) and allows only
propext, Classical.choice, and Quot.sound recursively.
[Cold-build certificate](certificates/LEAN_AUDIT.txt).

The second command uses only Python's integer arithmetic and
fractions. It explicitly perturbs the second diameter circle in
both directions for all 4,896 ordered triples of 18 rational
unit-circle points, checking its two witness powers vanish and the
first carrier's powers have opposite signs. Those 18 points are
not a regular polygon and are used only for the local crossing
regression. It also checks every carrier label and every
nonidentity rotation at orders 3 through 65, with the antipodal
circle labels identified. It verifies that fixed labels are centered
and two-label swaps use a half-turn. It does not enumerate regions
or establish an exact count at any order. [Exact regression output](certificates/INDEPENDENT_EXACT_REGRESSIONS.json).
