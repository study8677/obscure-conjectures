# Order 325: paired-half bounds in the four-C₆ profiles

Three exact dual certificates reduce the permissible total number of paired C₆ half vertices to 78, 82, and 82, respectively. Each of these three component profiles therefore needs pure halves in at least two C₆ components and contains a cross-component pure nonedge. The two K₂,₈ profiles additionally require all four C₆ sources to have paired halves and exactly two pure exterior classes each; cross-source pure adjacency must be a consistently labeled perfect matching of those classes. The rigid pattern needs at least 72 large-side paired halves, but both certified caps are 59. This excludes the two K₂,₈ profiles; the K₂,₆ profile remains open. The complete spectral row is not excluded.

From the repository root, run:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-325-four-c6-paired-caps/scripts/check.py
```

The verifier uses the standard library and earlier checkpoints in the same branch. It replays the count systems and integer duals, enumerates the six-bit distance-three code bound, and checks the exact rational arithmetic for the dot and energy tests, including a screen that excludes 20 and 17 types within the two rigid configurations. The derivations and scope are in [PROOF.md](PROOF.md); the stored evidence is in [certificates/](certificates/). This checkpoint makes no Lean or independent-review claim.
