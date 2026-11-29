# Formal Disproof: Remoteness-Minimizing Trees with Given Segment Sequence

This repository contains a complete mathematical disproof and **first-principles Lean 4 formalization** (zero external dependencies) refuting **Conjecture 4.4** of:

> Imran Allie, Brandon Du Preez, Zion Hefty, and Sonwabile Mafunda,  
> *Proximity and Remoteness in Trees with given Segment Sequence*, arXiv:2611.27685 (November 2026).

> **Conjecture 4.4 (Refuted).** *Let $D = (\ell_1, \ell_2, \dots, \ell_k)$ be a segment sequence. Then the $D$-tree with minimum remoteness is starlike or a $(\Delta, 2)$-$D$-tree.*

## Summary of Formally Verified Counterexamples

We formally prove in Lean 4 that three explicit $(\Delta, 3)$-$D$-trees strictly beat **every** $D$-tree with at most $2$ branch vertices (starlike, $(\Delta, 2)$, and path) for each fixed segment sequence $D$:

| Example (among the three reported) | Segment Sequence $D$ | Order $n$ | Segments $k$ | Starlike $M$ | Best $(\Delta,2)$ $M$ | Witness $(\Delta,3)$ $M$ | Lean Theorem |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| Smallest order reported | $[50, 21, 10, 10, 9, 9, 9, 1^6]$ | $125$ | $13$ | $5457$ | $5270$ | **$5268$** | `Remoteness.disproof_D125` |
| Fewest distinct lengths reported ($4$) | $[127, 42, 12, 12, 12, 1^5]$ | $211$ | $10$ | $19811$ | $19374$ | **$19373$** | `Remoteness.disproof_D211` |
| Fewest segments reported | $[336, 193, 27, 10, 10, 1^3]$ | $580$ | $8$ | $157476$ | $157046$ | **$157045$** | `Remoteness.disproof_D580` |

*Note:* The Lean proofs and Python enumerations are exhaustive over all $h \le 2$ $D$-trees **for each fixed sequence $D$**, not globally across all segment sequences; the row labels compare the three counterexamples reported here. See [`DISPROOF.md`](DISPROOF.md) for the complete self-contained human-readable proof—including an analytic proof explaining why the authors' computer search over the two-parameter multiplicity pattern $D = (b\ell, c\ell, \ell, \dots, \ell)$ could never find a $(\Delta, 3)$-tree counterexample—and [`codex_review.md`](codex_review.md) for the independent adversarial peer review report.

## Headline Lean 4 Theorem

```lean
theorem Remoteness.conjecture_allie_et_al_false :
    ∃ (D : List Nat) (nStar : Nat) (TStar : SimpleGraph nStar),
      IsTree TStar ∧
      HasSegmentSequence TStar D ∧
      numBranchVertices TStar = 3 ∧
      ∀ (m : Nat) (G : SimpleGraph m),
        IsTree G → HasSegmentSequence G D → numBranchVertices G ≤ 2 →
        RemotenessLt TStar G
```

## Verification

### 1. Lean 4 Formal Proof (`leanprover/lean4:v4.36.0`, zero dependencies)

```bash
lake build
```

Verify zero warnings across all modules:

```bash
for f in Remoteness/Graph.lean Remoteness/Segment.lean Remoteness/ChainTree.lean Remoteness/Disproof.lean Remoteness.lean; do
  lake env lean -DwarningAsError=true "$f"
done
```

Audit axioms (confirms only `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`):

```bash
lake env lean --stdin <<'EOF'
import Remoteness
#print axioms Remoteness.conjecture_allie_et_al_false
#print axioms Remoteness.disproof_D125
#print axioms Remoteness.disproof_D211
#print axioms Remoteness.disproof_D580
EOF
```

### 2. Independent Python Verification (All-Pairs BFS + Exhaustive $h \le 2$ Enumeration)

```bash
python3 scripts/verify_disproof.py
```

## Repository Structure

```text
.
├── DISPROOF.md               # Self-contained mathematical disproof & analytic explanation
├── README.md                 # Overview and verification commands
├── lakefile.toml             # Zero-dependency Lean 4 project config
├── lean-toolchain            # leanprover/lean4:v4.36.0
├── Remoteness.lean           # Root library module
├── Remoteness/
│   ├── Graph.lean            # First-principles finite graphs, trees, distances, remoteness
│   ├── Segment.lean          # Segment decompositions & universal h=1, h=2 lower bounds
│   ├── ChainTree.lean        # ParentTree, ChainTiling, and parametric (Delta, 3)-trees
│   └── Disproof.lean         # Formal disproofs for D125, D211, D580 & headline theorem
└── scripts/
    └── verify_disproof.py    # Independent Python BFS + exhaustive h<=2 verifier
```
