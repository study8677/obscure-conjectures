# Order 325: the remaining K₂,₆ profile has no realization

This excludes the component profile `0,19,20,23,23,23,23`. It closes this specific one-complete-base component family, not the entire degree-36/37 spectral row or the resistance-regular conjecture.

From the repository root, reproduce the exact check with:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-325-k26-all-four-paired/scripts/check.py
```

The standard-library script replays count bounds, verifies the rational small Gram exclusions, and exhausts the finite sign-word and integer Gram cases. See [the proof](PROOF.md) and [the replay fixtures and output](certificates/). This partial project checkpoint does not claim Lean or independent Codex approval.
