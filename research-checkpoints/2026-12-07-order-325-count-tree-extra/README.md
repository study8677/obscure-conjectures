# Order 325: exact count trees for two further profiles

The mixed component profiles `1,17,19,20,20,23,23` and
`1,18,19,20,20,22,23` are excluded.
Start from the [verified integer count bounds](../2026-12-07-order-325-integer-type-count-bounds/README.md),
propagate the earlier [orthogonal-block triples](../2026-12-07-order-325-orthogonal-block-gram/PROOF.md),
and split over the remaining integer counts. The certificates contain
26 covering splits and 28 leaves: 20 rational dual, 7 residue,
and one propagated contradiction. This leaves 12 profiles in the mixed family only.

    python3 scripts/check.py

Run within a checkout of the progress branch. The standard-library
verifier replays the premises and the two exact JSON trees.
