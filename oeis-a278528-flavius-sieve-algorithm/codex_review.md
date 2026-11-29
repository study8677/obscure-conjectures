# Codex Adversarial Peer Review Log

## Round 1 Review

**Peer Review**

I audited all four files. The Lean theorem checks, and I found no off-by-one error in the formal model. Two issues block approval: a false claim about when the position tracker is defined in `PROOF.md`, and a published-data verification claim that the repository’s script does not reproduce.

**Lean And OEIS**
- At `lean/OEISA278528.lean:45`, `flaviusList` starts with \(1,\ldots,N\) and deletes every \((r+1)\)-st **position** in round \(r\), not every value divisible by \(r+1\). This matches A000960. The theorem at `lean/OEISA278528.lean:941` applies to every \(N\ge n\) and checks actual membership and survivor rank, not just agreement with another recurrence. Appending a tail does not change the deletion decisions for the prefix. citeturn0search0
- At `lean/OEISA278528.lean:401`, the step increments the modulus and records the signed difference \(C=A-B\) from **before** the update. Although `kurkovIter` continues unconditionally, `HaltsAt` selects the **first** equality, so later states cannot be mistaken for the output. `kurkovOutput` implements \([C>0]C\). The related OEIS entry corroborates the elimination-round and zero-for-survivor convention, but I could not independently retrieve Kurkov’s May 19, 2025 submission or the A278528 b-file. Exact fidelity to that dated source remains unverified. citeturn2search1
- `lean lean/OEISA278528.lean` exited **0** with one **elan** release-query warning and no Lean source warnings. With `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0`, the command exited **0 with zero warnings**. The axiom audit of public and private declarations found only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`, no `Lean.ofReduceBool`, and no executable `native_decide`.

**Mathematical Proof**
- **Blocking — the tracker’s stated domain is false.** At `PROOF.md:41`, “provided \(n\) has not been removed” is not enough to ensure \(x_r\) exists or \(x_r\ge r\). For \(n=1\) and \(N\ge2\), the tracker has already stopped before round 2, but \(1\) remains at literal position \(1<2\). Restrict the claim to rounds the tracker actually reaches, and make the same distinction in `PROOF.md:45` and `PROOF.md:52`.
- The Euclidean-division argument at `PROOF.md:56` checks out. Writing \(x_m=(m+1)q+s\) and \(y=x_m-q\) gives \(A_m=(m+1)(y-m)+(m-s)\) and \(B_m=(m+1)(y-m)-s\). The quotients agree when \(s=0\); when \(s>0\), \(y\ge m+1\), so the quotient for \(B_m\) is \(y-m-1\ge0\). Both state variables start nonnegative for \(n\ge1\) and stay nonnegative because the updates take absolute values.
- The survivor boundary \(y=m+1\) gives \((A_{m+1},B_{m+1})=(0,m+1)\), **not** equality. The next step gives \((m+2,m+2)\) and records \(C=-(m+1)\). The edge cases at `PROOF.md:116` agree: for \(n=1,2,3\), the triples \((T,C,\mathrm{output})\) are \((2,-1,0)\), \((2,1,1)\), and \((3,-2,0)\).

**Verifier And README**
- **Blocking — the documented test overstates its coverage.** `README.md:63` claims verification of all **10,707** published b-file terms. `scripts/verify_sieve.cpp:48` checks only **120 embedded A278528 terms**. The stress test at `scripts/verify_sieve.cpp:74` compares two local computations and counts survivors from the local rank recurrence; it does not compare against published A000960 data. Narrow the claims or provide pinned source data and a command that actually compares against it.
- The C++17 `g++ -fsyntax-only` check exited **0**, with SDK-discovery diagnostics from `xcrun`; direct Clang with the SDK specified passed cleanly. Add `<cstdlib>` for `std::llabs` at `scripts/verify_sieve.cpp:41` rather than relying on a transitive include. An independent literal-list check through **50,000** matched the loop’s signed \(C\) and first stopping step for every input, as well as all 120 embedded outputs. I did not rerun the compiled 10-million-input stress test.

VERDICT: NEEDS_REVISION
---

## Round 2 Review

**Round 2 Peer Review**
- **Blocking — tracker domain:** `PROOF.md:41` and `PROOF.md:52` now restrict the bound to rounds the tracker reaches. But the proof at `PROOF.md:48` still names the new position \(x_{r+1}\) whenever \(n\) is not removed. At \(x_r=r\), \(n\) stays at position \(r\), but the tracker stops and \(x_{r+1}\) is undefined. Add the \(x_r>r\) condition before naming \(x_{r+1}\).
- **README scope fixed:** `README.md:64` distinguishes the 120 embedded A278528 terms from the local 10-million-input cross-check. For consistency, `scripts/verify_sieve.cpp:103` should say the rank check is local rather than “matches A000960 rank exactly.”
- **C++ include fixed:** `scripts/verify_sieve.cpp:4` includes `<cstdlib>` for `std::llabs`. The C++17 syntax check passed cleanly with direct Clang and an explicit SDK. The stress test was not rerun.
- **Lean passed:** `lean lean/OEISA278528.lean` exited 0 and printed the expected axiom lists, with only an elan release-query warning.

VERDICT: NEEDS_REVISION
---

## Round 3 Final Sign-Off

- `PROOF.md:48` names \(x_{r+1}\) only after requiring \(x_r > r\) and \((r+1)\nmid x_r\).
- `scripts/verify_sieve.cpp:103` explicitly describes the comparison as matching the local survivor rank recurrence, not OEIS A000960 ranks.

VERDICT: APPROVED