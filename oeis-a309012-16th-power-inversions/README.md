# Formal Proof of OEIS A309012 (Zhi-Wei Sun's Parity Conjecture for 16th-Power Residue Inversions)

A complete, elementary, machine-checked proof in **standalone pure Lean 4** (zero Mathlib, zero external dependencies, zero `sorry`, zero `native_decide`) of Zhi-Wei Sun's July 6, 2019 parity conjecture for [OEIS A309012](https://oeis.org/A309012).

- [Complete mathematical proof](PROOF.md)
- [Peer review](codex_review.md)

## Conjecture (Now Theorem)

For an odd prime $p$, let
$$
N_{16}(p) \;=\; \bigl|\bigl\{(i, j) : 0 < i < j < p/2 \text{ and } (i^{16} \bmod p) > (j^{16} \bmod p)\bigr\}\bigr|,
$$
and let $\operatorname{legPosCount}(p) = |\{0 < k < p/4 : (k/p) = 1\}|$. Then:

1. If $p \equiv 1 \pmod{16}$, then $2 \mid N_{16}(p)$ (`N16 p % 2 = 0`).
2. If $p \equiv 9 \pmod{16}$, then $N_{16}(p) \equiv \operatorname{legPosCount}(p) \pmod 2$ (`N16 p % 2 = legPosCount p % 2`).
3. If $p \equiv 3 \text{ or } 5 \pmod 8$, then $N_{16}(p) \equiv \lfloor (p - 3)/8 \rfloor \pmod 2$ (`N16 p % 2 = ((p - 3) / 8) % 2`).

In Lean 4 (`A309012.lean`):

```lean
theorem oeis_a309012_conjecture {p : Nat} (hp : IsPrime p) :
    (p % 16 = 1 → N16 p % 2 = 0) ∧
    (p % 16 = 9 → N16 p % 2 = legPosCount p % 2) ∧
    ((p % 8 = 3 ∨ p % 8 = 5) → N16 p % 2 = ((p - 3) / 8) % 2)
```

## Proof Highlights

- **Zero real/complex analysis, zero trigonometric functions, zero class number formulas, zero Gauss sums.**
- **Cases $p \equiv 1 \pmod{16}$, $9 \pmod{16}$, and $5 \pmod 8$** are proved uniformly via the Half-Range Difference-of-Squares Lemma, a Master Parity Congruence $(-1)^{N_{16}(p)} \equiv (-1)^{(d/2) t(t+1)/2} (2d)^{(p-1)/4} \pmod p$ for $p \equiv 1 \pmod 4$, and a 5-line self-contained proof of the quarter-range quadratic-residue sign congruence $2^{(p-1)/4} \equiv (-1)^{\operatorname{legPosCount}(p)} \pmod p$ for $p \equiv 1 \pmod 8$.
- **Case $p \equiv 3 \pmod 8$** reduces via permutation conjugation to proving $2 \mid N_2(p)$, which is established purely algebraically over $\mathbb{Z}[X]$ and $\mathbb{Z}[u]$ using:
  - the Paley difference set of quadratic residues mod $p$,
  - Eisenstein irreducibility and primality of $\Phi_p(X)$ in $\mathbb{Z}[X]$,
  - the $X = 1 - T$ shift and $T^N$-cancellation modulo $\Psi_p(T)$, and
  - a Chebyshev palindromic lift $X = Y^2$ combined with exact integer dyadic bisection and the Cassini interlacing identity $S_d^2 - S_{d-1} S_{d+1} = 1$.

See [`PROOF.md`](PROOF.md) for the complete self-contained mathematical proof and line-by-line correspondence to Lean 4.

## Repository Layout

| File | Lines | Contents |
| :--- | ---: | :--- |
| `A309012.lean` | 47 | Root module exporting `a309012_mod8_eq3_or_5` and unified `oeis_a309012_conjecture` |
| `A309012/Basic.lean` | 1,941 | Definitions (`IsPrime`, `N16`, `Npow`, `legPosCount`), Fermat, Wilson, primitive roots, Gauss's Lemma, Euler's criterion |
| `A309012/HalfRangeDiff.lean` | 1,676 | Half-range difference lemma, intra-fiber and full difference-of-squares products (`p ≡ 1 mod 4` and `p ≡ 3 mod 8`) |
| `A309012/CaseMod4Eq1.lean` | 2,016 | Master parity formula for `p ≡ 1 (mod 4)`, quarter-range QR sign congruence (`p ≡ 1 mod 8`), proofs of Parts 1, 2, and 3a (`p ≡ 1, 9 mod 16`, `5 mod 8`) |
| `A309012/PolyRing.lean` | 2,026 | Ring `ℤ[X]`, monic/pseudo division, Gauss's Lemma, Eisenstein irreducibility, `phiP_prime`, `cancel_T_pow_dvd_psiP` |
| `A309012/Chebyshev.lean` | 1,716 | Chebyshev polynomials `S_d`, Cassini identity, palindromic lift `lift_n`, descent `chebS_dvd_of_lift_dvd`, dyadic bisection obstruction `chebS_not_dvd_pos_plus_const` |
| `A309012/CaseMod8Eq3.lean` | 3,053 | Permutation reduction `N16 → N2`, Paley difference set, `P(X)^2 ≡ p^(2k) (mod Φ_p)`, `X = 1 - T` sign pin, Chebyshev lift, proof of Part 3b (`p ≡ 3 mod 8`) |
| `scripts/verify_a309012.py` | — | Independent Python verification of the 60 displayed OEIS A309012 terms (`p = 2..281`), all 302 odd primes `p ≤ 2000` (224 parity comparisons), the master parity formula (`p ≡ 1 mod 4`, `p ≤ 2000`), and selected intermediate identities (`p ≤ 500`) |
| `PROOF.md` | — | Complete self-contained mathematical proof |
| `codex_review.md` | — | Adversarial peer review report |

## Building and Verification

Requires Lean 4 toolchain `leanprover/lean4:v4.36.0` (specified in `lean-toolchain`; no Mathlib download required).

```bash
# 1. Build the entire Lean 4 library
lake build

# 2. Strict zero-warning check on every module (fails immediately on any error)
for f in A309012/Basic.lean A309012/HalfRangeDiff.lean A309012/CaseMod4Eq1.lean \
         A309012/PolyRing.lean A309012/Chebyshev.lean A309012/CaseMod8Eq3.lean \
         A309012.lean; do
  lake env lean -DwarningAsError=true "$f" || exit 1
done

# 3. Verify standard axioms only ([propext, Classical.choice, Quot.sound])
printf 'import A309012\n#print axioms A309012.oeis_a309012_conjecture\n' | lake env lean --stdin

# 4. Run independent Python computational verification
python3 scripts/verify_a309012.py
```

### Verification Summary

- `lake build`: **exit 0** (`Build completed successfully (16 jobs).`)
- `lake env lean -DwarningAsError=true`: **exit 0** on all 7 `.lean` files (zero errors, zero warnings)
- `#print axioms A309012.oeis_a309012_conjecture`: `[propext, Classical.choice, Quot.sound]`
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`
- `python3 scripts/verify_a309012.py`: **exit 0** — verifies:
  - all 60 displayed OEIS A309012 terms (`a(1)..a(60)`, primes `p = 2..281`);
  - all 302 odd primes `p ≤ 2000`, performing 224 parity comparisons (`34` primes `≡ 1 mod 16`, `34` primes `≡ 9 mod 16`, `77` primes `≡ 3 mod 8`, `79` primes `≡ 5 mod 8`; the `78` primes `≡ 7 mod 8` impose no congruence);
  - the master parity formula for all 147 primes `p ≡ 1 (mod 4)` with `p ≤ 2000`;
  - selected intermediate identities for odd primes `p ≤ 500`: `full_diff_sq_prod_mod4_eq1` (44 primes `p ≡ 1 mod 4`), `two_pow_quarter_mod8_eq1` (20 primes `p ≡ 1 mod 8`), `full_diff_sq_prod_mod8_eq3` and `n2_even_mod8_eq3` (25 primes `p ≡ 3 mod 8`), and `n16_mod2_eq_n2_add_k` / `paleyCount_eq` / `sum_qrList_dvd_p` (24 primes `p ≡ 3 mod 8` with `p ≥ 11`).
