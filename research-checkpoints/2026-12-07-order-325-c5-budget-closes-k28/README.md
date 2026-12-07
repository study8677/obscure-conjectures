# Order 325: a C₅ exterior budget excludes two more profiles

The two remaining K₂,₈ profiles with C₅ components are impossible. Their required C₅ half vertices consume part of the common exterior direction's squared norm, leaving too little for the C₆ components. This is a component-profile exclusion, not a resolution of the spectral row or the conjecture.

Run the standard-library verifier from the repository root:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-325-c5-budget-closes-k28/scripts/check.py
```

See [the proof](PROOF.md) and [the replay fixtures and output](certificates/). The script replays the earlier count certificates and exact rational inequalities used below. It does not claim Lean certification or independent Codex review.
