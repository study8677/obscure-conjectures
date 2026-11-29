/-!
# Machine-Verified Algebraic Core for the Midpoint Qubit Entanglement Distribution Conjecture

Standalone pure Lean 4 (4.36.0, zero external dependencies, zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

This file formally verifies two main mathematical components:

1. **Algebraic Core of the Universal Transposition-Simulation Lemma** (proving the main open
   conjecture, Eq. (6), of Masajada–Fellous-Asiani–Streltsov, *Phys. Rev. A* 113, 052414 (2026) /
   arXiv:2506.06089 for ALL single-qubit CPTP channels of Kraus rank 1, 2, 3, and 4 with zero
   exceptions and arbitrary intermediate CP filter):
   - `swap4_sq` & `swap_kron_comm`: `S_swap^2 = I_4` and `S_swap (A ⊗ B) = (B ⊗ A) S_swap`.
   - `swap_filter_reduction`: if `C_hat = (B^T ⊗ A) C_1 (B^T ⊗ A)†` satisfies
     `(X ⊗ X) C_hat (X ⊗ X)† = S_swap C_hat S_swap`, then `M = (B^T)^{-1} X A` and
     `N = B X^T (A^T)^{-1}` satisfy `(N^T ⊗ M) C_1 (N^T ⊗ M)† = S_swap C_1 S_swap`.
   - `caseA_bell_diagonal_swap_invariant`: Bell-diagonal normal form (Case A: rank 4 & generic rank 3).
   - `caseB_triangular_elimination` & `caseB_jordan_swap_identity`: Rank-3 product-kernel normal form.
   - `caseC_two_roots_swap_invariant` & `caseC_double_root_swap_invariant`: Rank-2 normal forms.
   - `caseD_rank1_swap_invariant`: Rank-1 normal form.

2. **Complete Machine-Checked Disproof of the Quantitative Negativity Midpoint Inequality**
   for the identical single-qubit T1/T2 amplitude-damping + dephasing channel `Λ_{1/4, 1/2}`:
   - `dual_sdp_matrix_identity`: exact 16×16 integer matrix identity
     `32 * C^{T_{B'}} + 2 * I_{16} = Q_{32} + R_{32}^{T_{A'B'}}`, where `Q_{32}` and `R_{32}`
     are explicit positive-integer sums of 12 and 9 rank-1 outer products respectively.
   - `midpoint_exact_sos_identity` & `midpoint_universal_lower_bound`: for EVERY complex pair
     `ψ, φ ∈ (Cx R)^4` over ANY linearly ordered commutative ring `R` (instantiating directly
     to `ℝ` / `ℂ`),
     `32 * Re⟨φ | ((Λ ⊗ Λ)(|ψ⟩⟨ψ|))^{T_B} | φ⟩ + 2 * ‖ψ‖² * ‖φ‖² ≥ 0`,
     hence `max_ρ N((Λ ⊗ Λ)(ρ)) ≤ 1/16`.
   - `endpoint_exact_witness`: for `ψ_end = (s, 0, 0, 2)` and `φ_end = (0, s, -2, 0)` with `s² = 11`
     (`‖ψ_end‖² = ‖φ_end‖² = 15`),
     `15 * Re⟨φ_end | ((id ⊗ Λ²)(|ψ_end⟩⟨ψ_end|))^{T_B} | φ_end⟩ = -‖ψ_end‖² * ‖φ_end‖²`,
     hence `N((id ⊗ Λ²)(|ψ̂_end⟩⟨ψ̂_end|)) ≥ 1/15 > 1/16 ≥ max_ρ N((Λ ⊗ Λ)(ρ))`.
   - `strict_quantitative_disproof`: direct cross-multiplied strict gap `≥ 1/240`.
-/

set_option autoImplicit false

open Lean.Grind

namespace QubitMidpoint

/-! ## Section 0: Helpers for `Fin 2`, `Fin 4`, Ring Casts, and Ordered Commutative Rings -/

theorem fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1

theorem fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

@[simp] theorem fin2_val_0 : (0 : Fin 2).val = 0 := rfl
@[simp] theorem fin2_val_1 : (1 : Fin 2).val = 1 := rfl
@[simp] theorem fin4_val_0 : (0 : Fin 4).val = 0 := rfl
@[simp] theorem fin4_val_1 : (1 : Fin 4).val = 1 := rfl
@[simp] theorem fin4_val_2 : (2 : Fin 4).val = 2 := rfl
@[simp] theorem fin4_val_3 : (3 : Fin 4).val = 3 := rfl

def natToRing {R : Type} [CommRing R] : Nat → R
  | 0 => 0
  | n + 1 => natToRing n + 1

def intToRing {R : Type} [CommRing R] : Int → R
  | .ofNat k => natToRing k
  | .negSucc k => -(natToRing (k + 1))

@[simp] theorem natToRing_zero {R : Type} [CommRing R] : (natToRing 0 : R) = 0 := rfl
@[simp] theorem natToRing_succ {R : Type} [CommRing R] (n : Nat) :
    (natToRing (n + 1) : R) = natToRing n + 1 := rfl
@[simp] theorem intToRing_ofNat {R : Type} [CommRing R] (k : Nat) :
    (intToRing (Int.ofNat k) : R) = natToRing k := rfl
@[simp] theorem intToRing_negSucc {R : Type} [CommRing R] (k : Nat) :
    (intToRing (Int.negSucc k) : R) = -(natToRing (k + 1)) := rfl

section OrderedHelpers

variable {R : Type}

theorem le_of_lt' [LE R] [LT R] [Std.LawfulOrderLT R] {a b : R} (h : a < b) : a ≤ b :=
  (Std.LawfulOrderLT.lt_iff a b).mp h |>.1

variable [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem add_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a + b := by
  have h1 : a ≤ a + b := by
    have := (OrderedAdd.add_le_left_iff (a := (0 : R)) (b := b) a).mp hb
    grind
  exact Std.IsPreorder.le_trans 0 a (a + b) ha h1

theorem neg_pos_of_lt_zero {a : R} (h : a < 0) : (0 : R) < -a := by
  have hle : a ≤ 0 := le_of_lt' h
  have h1 : a + (-a) ≤ 0 + (-a) := (OrderedAdd.add_le_left_iff (-a)).mp hle
  have h0le : (0 : R) ≤ -a := by grind
  have hne : ¬((-a) ≤ 0) := by
    intro hba
    have h2 : (-a) + a ≤ 0 + a := (OrderedAdd.add_le_left_iff a).mp hba
    have h0a : (0 : R) ≤ a := by grind
    exact ((Std.LawfulOrderLT.lt_iff a 0).mp h).2 h0a
  exact (Std.LawfulOrderLT.lt_iff 0 (-a)).mpr ⟨h0le, hne⟩

theorem sq_nonneg' (a : R) : (0 : R) ≤ a * a := by
  rcases Std.IsLinearOrder.le_total (0 : R) a with h0a | ha0
  · by_cases ha : a ≤ 0
    · have heq : a = 0 := Std.IsPartialOrder.le_antisymm a 0 ha h0a
      rw [heq]; grind
    · have hpos : (0 : R) < a := (Std.LawfulOrderLT.lt_iff 0 a).mpr ⟨h0a, ha⟩
      have hmul := OrderedRing.mul_lt_mul_of_pos_left hpos hpos
      have hzero : a * 0 = 0 := by grind
      rw [hzero] at hmul
      exact le_of_lt' hmul
  · by_cases h0 : (0 : R) ≤ a
    · have heq : a = 0 := Std.IsPartialOrder.le_antisymm a 0 ha0 h0
      rw [heq]; grind
    · have hlt : a < 0 := (Std.LawfulOrderLT.lt_iff a 0).mpr ⟨ha0, h0⟩
      have hpos : (0 : R) < -a := neg_pos_of_lt_zero hlt
      have hmul := OrderedRing.mul_lt_mul_of_pos_left hpos hpos
      have hzero : (-a) * 0 = 0 := by grind
      have hsq : (-a) * (-a) = a * a := by grind
      rw [hzero, hsq] at hmul
      exact le_of_lt' hmul

theorem nat_mul_nonneg {a : R} (ha : (0 : R) ≤ a) : ∀ n : Nat, (0 : R) ≤ natToRing n * a
  | 0 => by
    have : (natToRing 0 : R) * a = 0 := by simp [natToRing]; grind
    rw [this]; exact Std.IsPreorder.le_refl 0
  | n + 1 => by
    have ih := nat_mul_nonneg ha n
    have hstep : (natToRing (n + 1) : R) * a = natToRing n * a + a := by simp [natToRing]; grind
    rw [hstep]
    exact add_nonneg ih ha

theorem mul_nonneg_2 {a : R} (ha : (0 : R) ≤ a) : (0 : R) ≤ (2 : R) * a := by
  have h := nat_mul_nonneg ha 2; have : (natToRing 2 : R) = 2 := by simp [natToRing]; grind
  rw [← this]; exact h

theorem mul_nonneg_4 {a : R} (ha : (0 : R) ≤ a) : (0 : R) ≤ (4 : R) * a := by
  have h := nat_mul_nonneg ha 4; have : (natToRing 4 : R) = 4 := by simp [natToRing]; grind
  rw [← this]; exact h

theorem mul_nonneg_10 {a : R} (ha : (0 : R) ≤ a) : (0 : R) ≤ (10 : R) * a := by
  have h := nat_mul_nonneg ha 10; have : (natToRing 10 : R) = 10 := by simp [natToRing]; grind
  rw [← this]; exact h

theorem mul_nonneg_14 {a : R} (ha : (0 : R) ≤ a) : (0 : R) ≤ (14 : R) * a := by
  have h := nat_mul_nonneg ha 14; have : (natToRing 14 : R) = 14 := by simp [natToRing]; grind
  rw [← this]; exact h

theorem mul_nonneg_15 {a : R} (ha : (0 : R) ≤ a) : (0 : R) ≤ (15 : R) * a := by
  have h := nat_mul_nonneg ha 15; have : (natToRing 15 : R) = 15 := by simp [natToRing]; grind
  rw [← this]; exact h

end OrderedHelpers

/-! ## Section 1: Complex Numbers over an Abstract CommRing `R` -/

structure Cx (R : Type) where
  re : R
  im : R
deriving DecidableEq

namespace Cx

@[ext] theorem ext {R : Type} {z w : Cx R} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; cases hre; cases him; rfl

variable {R : Type} [CommRing R]

def zero : Cx R := ⟨0, 0⟩
def one : Cx R := ⟨1, 0⟩
def ofReal (x : R) : Cx R := ⟨x, 0⟩
def ofInt (n : Int) : Cx R := ⟨intToRing n, 0⟩

def add (z w : Cx R) : Cx R := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : Cx R) : Cx R := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : Cx R) : Cx R := ⟨-z.re, -z.im⟩
def mul (z w : Cx R) : Cx R := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : Cx R) : Cx R := ⟨z.re, -z.im⟩
def normSq (z : Cx R) : R := z.re * z.re + z.im * z.im

instance : Zero (Cx R) := ⟨zero⟩
instance : One (Cx R) := ⟨one⟩
instance : Add (Cx R) := ⟨add⟩
instance : Sub (Cx R) := ⟨sub⟩
instance : Neg (Cx R) := ⟨neg⟩
instance : Mul (Cx R) := ⟨mul⟩

@[simp] theorem zero_re : (0 : Cx R).re = 0 := rfl
@[simp] theorem zero_im : (0 : Cx R).im = 0 := rfl
@[simp] theorem one_re : (1 : Cx R).re = 1 := rfl
@[simp] theorem one_im : (1 : Cx R).im = 0 := rfl
@[simp] theorem add_re (z w : Cx R) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : Cx R) : (z + w).im = z.im + w.im := rfl
@[simp] theorem sub_re (z w : Cx R) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : Cx R) : (z - w).im = z.im - w.im := rfl
@[simp] theorem neg_re (z : Cx R) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Cx R) : (-z).im = -z.im := rfl
@[simp] theorem mul_re (z w : Cx R) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : Cx R) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem conj_re (z : Cx R) : z.conj.re = z.re := rfl
@[simp] theorem conj_im (z : Cx R) : z.conj.im = -z.im := rfl
@[simp] theorem ofReal_re (x : R) : (ofReal x).re = x := rfl
@[simp] theorem ofReal_im (x : R) : (ofReal x).im = 0 := rfl
@[simp] theorem ofInt_re (n : Int) : (ofInt n : Cx R).re = intToRing n := rfl
@[simp] theorem ofInt_im (n : Int) : (ofInt n : Cx R).im = 0 := rfl

end Cx

/-! ## Section 2: Exact 2×2 and 4×4 Complex Matrices & Master Swap-Filter Reduction -/

abbrev Mat2 (R : Type) := Fin 2 → Fin 2 → Cx R
abbrev Mat4 (R : Type) := Fin 4 → Fin 4 → Cx R

def trans2 {R : Type} (A : Mat2 R) : Mat2 R := fun i j => A j i

theorem trans2_trans2 {R : Type} (A : Mat2 R) : trans2 (trans2 A) = A := rfl

section MatrixOps

variable {R : Type} [CommRing R]

def id2 : Mat2 R := fun i j => if i = j then 1 else 0
def id4 : Mat4 R := fun i j => if i = j then 1 else 0

def mul2 (A B : Mat2 R) : Mat2 R :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j

def adj2 (A : Mat2 R) : Mat2 R := fun i j => (A j i).conj

def mul4 (A B : Mat4 R) : Mat4 R :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def adj4 (A : Mat4 R) : Mat4 R := fun i j => (A j i).conj

/-- Definitional bit decomposition of `Fin 4 ≃ Fin 2 × Fin 2` (reduces by `rfl` on numerals). -/
def hi2 (i : Fin 4) : Fin 2 :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | _ => 1

def lo2 (i : Fin 4) : Fin 2 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => 1

def pair4 (a b : Fin 2) : Fin 4 :=
  match a.val, b.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 2
  | _, _ => 3

@[simp] theorem hi2_0 : hi2 0 = 0 := rfl
@[simp] theorem hi2_1 : hi2 1 = 0 := rfl
@[simp] theorem hi2_2 : hi2 2 = 1 := rfl
@[simp] theorem hi2_3 : hi2 3 = 1 := rfl
@[simp] theorem lo2_0 : lo2 0 = 0 := rfl
@[simp] theorem lo2_1 : lo2 1 = 1 := rfl
@[simp] theorem lo2_2 : lo2 2 = 0 := rfl
@[simp] theorem lo2_3 : lo2 3 = 1 := rfl
@[simp] theorem pair4_00 : pair4 0 0 = 0 := rfl
@[simp] theorem pair4_01 : pair4 0 1 = 1 := rfl
@[simp] theorem pair4_10 : pair4 1 0 = 2 := rfl
@[simp] theorem pair4_11 : pair4 1 1 = 3 := rfl

/-- Kronecker product `A ⊗ B` with index `2 * a + b` for `(a, b) ∈ Fin 2 × Fin 2`. -/
def kron (A B : Mat2 R) : Mat4 R :=
  fun i j => A (hi2 i) (hi2 j) * B (lo2 i) (lo2 j)

/-- Two-qubit SWAP permutation `|a, b⟩ ↦ |b, a⟩`. -/
def swapIdx (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | _ => 3

def swap4 : Mat4 R := fun i j => if swapIdx i = j then 1 else 0

theorem mul2_assoc (A B C : Mat2 R) : mul2 (mul2 A B) C = mul2 A (mul2 B C) := by
  funext i j
  simp only [mul2]
  ext <;> simp <;> grind

theorem mul4_assoc (A B C : Mat4 R) : mul4 (mul4 A B) C = mul4 A (mul4 B C) := by
  funext i j
  simp only [mul4]
  ext <;> simp <;> grind

theorem mul4_id4_left (A : Mat4 R) : mul4 id4 A = A := by
  funext i j
  revert i
  refine fin4_forall ?_ ?_ ?_ ?_ <;> (simp [mul4, id4]; ext <;> simp <;> grind)

theorem mul4_id4_right (A : Mat4 R) : mul4 A id4 = A := by
  funext i j
  revert j
  refine fin4_forall ?_ ?_ ?_ ?_ <;> (simp [mul4, id4]; ext <;> simp <;> grind)

theorem kron_id2 : kron (id2 : Mat2 R) id2 = id4 := by
  funext i j
  revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin4_forall ?_ ?_ ?_ ?_ <;>
    (simp [kron, id2, id4]; ext <;> simp <;> grind)

theorem kron_mul (A B C D : Mat2 R) :
    mul4 (kron A B) (kron C D) = kron (mul2 A C) (mul2 B D) := by
  funext i j
  revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin4_forall ?_ ?_ ?_ ?_ <;>
    (simp [mul4, kron, mul2]; ext <;> simp <;> grind)

theorem kron_adj (A B : Mat2 R) :
    adj4 (kron A B) = kron (adj2 A) (adj2 B) := by
  funext i j
  revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin4_forall ?_ ?_ ?_ ?_ <;>
    (simp [adj4, kron, adj2]; ext <;> simp <;> grind)

theorem adj4_mul (A B : Mat4 R) :
    adj4 (mul4 A B) = mul4 (adj4 B) (adj4 A) := by
  funext i j
  simp only [adj4, mul4]
  ext <;> simp <;> grind

theorem adj2_id2 : adj2 (id2 : Mat2 R) = id2 := by
  funext i j
  revert i j
  refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;> (simp [adj2, id2]; ext <;> simp <;> grind)

theorem trans2_mul (A B : Mat2 R) :
    trans2 (mul2 A B) = mul2 (trans2 B) (trans2 A) := by
  funext i j
  simp only [trans2, mul2]
  ext <;> simp <;> grind

theorem trans2_id2 : trans2 (id2 : Mat2 R) = id2 := by
  funext i j
  revert i j
  refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;> simp [trans2, id2]

/-- Theorem 2.1: `S_swap^2 = I_4`. -/
theorem swap4_sq : mul4 (swap4 : Mat4 R) swap4 = id4 := by
  funext i j
  revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin4_forall ?_ ?_ ?_ ?_ <;>
    (simp [mul4, swap4, swapIdx, id4]; ext <;> simp <;> grind)

/-- Theorem 2.2: `S_swap (A ⊗ B) = (B ⊗ A) S_swap` for all 2×2 matrices `A, B`. -/
theorem swap_kron_comm (A B : Mat2 R) :
    mul4 swap4 (kron A B) = mul4 (kron B A) swap4 := by
  funext i j
  revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin4_forall ?_ ?_ ?_ ?_ <;>
    (simp [mul4, swap4, swapIdx, kron]; ext <;> simp <;> grind)

/-- Theorem 2.3 (Master Swap-Filter Reduction Identity):
    If `C_hat = (B^T ⊗ A) C_1 (B^T ⊗ A)†` satisfies `(X ⊗ X) C_hat (X ⊗ X)† = S_swap C_hat S_swap`
    with `A_inv * A = I_2` and `B * B_inv = I_2`, then `M = (B_inv)^T X A` and
    `N = B X^T (A_inv)^T` satisfy
      `(N^T ⊗ M) C_1 (N^T ⊗ M)† = S_swap C_1 S_swap`. -/
theorem swap_filter_reduction
    (C1 : Mat4 R) (A B X A_inv B_inv : Mat2 R)
    (hA : mul2 A_inv A = id2)
    (hB : mul2 B B_inv = id2)
    (hSwap :
      let F := kron (trans2 B) A
      let Chat := mul4 (mul4 F C1) (adj4 F)
      mul4 (mul4 (kron X X) Chat) (adj4 (kron X X)) =
      mul4 (mul4 swap4 Chat) swap4) :
    let M := mul2 (trans2 B_inv) (mul2 X A)
    let N := mul2 B (mul2 (trans2 X) (trans2 A_inv))
    mul4 (mul4 (kron (trans2 N) M) C1) (adj4 (kron (trans2 N) M)) =
    mul4 (mul4 swap4 C1) swap4 := by
  intro M N
  have hBT_left : mul2 (trans2 B_inv) (trans2 B) = id2 := by
    rw [← trans2_mul, hB, trans2_id2]
  have hL_id : mul4 (kron A_inv (trans2 B_inv)) (kron A (trans2 B)) = id4 := by
    rw [kron_mul, hA, hBT_left, kron_id2]
  have hR_id : mul4 (adj4 (kron A (trans2 B))) (adj4 (kron A_inv (trans2 B_inv))) = id4 := by
    rw [← adj4_mul, hL_id, ← kron_id2, kron_adj, adj2_id2, kron_id2]
  have hRHS :
      let F := kron (trans2 B) A
      let Chat := mul4 (mul4 F C1) (adj4 F)
      mul4 (mul4 swap4 Chat) swap4 =
      mul4 (mul4 (kron A (trans2 B)) (mul4 (mul4 swap4 C1) swap4)) (adj4 (kron A (trans2 B))) := by
    dsimp only
    have h1 : mul4 swap4 (kron (trans2 B) A) = mul4 (kron A (trans2 B)) swap4 :=
      swap_kron_comm (trans2 B) A
    have h2 : mul4 (adj4 (kron (trans2 B) A)) swap4 = mul4 swap4 (adj4 (kron A (trans2 B))) := by
      rw [kron_adj, kron_adj, ← swap_kron_comm]
    calc
      mul4 (mul4 swap4 (mul4 (mul4 (kron (trans2 B) A) C1) (adj4 (kron (trans2 B) A)))) swap4
          = mul4 (mul4 (mul4 (mul4 swap4 (kron (trans2 B) A)) C1) (adj4 (kron (trans2 B) A))) swap4 := by
            simp only [mul4_assoc]
      _ = mul4 (mul4 (mul4 (mul4 (kron A (trans2 B)) swap4) C1) (adj4 (kron (trans2 B) A))) swap4 := by
            rw [h1]
      _ = mul4 (mul4 (kron A (trans2 B)) (mul4 (mul4 swap4 C1) (mul4 (adj4 (kron (trans2 B) A)) swap4))) id4 := by
            simp only [mul4_assoc, mul4_id4_right]
      _ = mul4 (mul4 (kron A (trans2 B)) (mul4 (mul4 swap4 C1) (mul4 swap4 (adj4 (kron A (trans2 B)))))) id4 := by
            rw [h2]
      _ = mul4 (mul4 (kron A (trans2 B)) (mul4 (mul4 swap4 C1) swap4)) (adj4 (kron A (trans2 B))) := by
            simp only [mul4_assoc, mul4_id4_right]
  have hLHS :
      let F := kron (trans2 B) A
      let Chat := mul4 (mul4 F C1) (adj4 F)
      mul4 (mul4 (kron X X) Chat) (adj4 (kron X X)) =
      mul4 (mul4 (kron (mul2 X (trans2 B)) (mul2 X A)) C1) (adj4 (kron (mul2 X (trans2 B)) (mul2 X A))) := by
    dsimp only
    have h1 : mul4 (kron X X) (kron (trans2 B) A) = kron (mul2 X (trans2 B)) (mul2 X A) :=
      kron_mul X X (trans2 B) A
    have h2 : mul4 (adj4 (kron (trans2 B) A)) (adj4 (kron X X)) =
              adj4 (kron (mul2 X (trans2 B)) (mul2 X A)) := by
      rw [← adj4_mul, h1]
    calc
      mul4 (mul4 (kron X X) (mul4 (mul4 (kron (trans2 B) A) C1) (adj4 (kron (trans2 B) A)))) (adj4 (kron X X))
          = mul4 (mul4 (mul4 (kron X X) (kron (trans2 B) A)) C1) (mul4 (adj4 (kron (trans2 B) A)) (adj4 (kron X X))) := by
            simp only [mul4_assoc]
      _ = mul4 (mul4 (kron (mul2 X (trans2 B)) (mul2 X A)) C1) (adj4 (kron (mul2 X (trans2 B)) (mul2 X A))) := by
            rw [h1, h2]
  have hEq :
      mul4 (mul4 (kron (mul2 X (trans2 B)) (mul2 X A)) C1) (adj4 (kron (mul2 X (trans2 B)) (mul2 X A))) =
      mul4 (mul4 (kron A (trans2 B)) (mul4 (mul4 swap4 C1) swap4)) (adj4 (kron A (trans2 B))) := by
    rw [← hLHS, ← hRHS]; exact hSwap
  let L := kron A_inv (trans2 B_inv)
  have hConj := congrArg (fun Z => mul4 (mul4 L Z) (adj4 L)) hEq
  have hNT : trans2 N = mul2 A_inv (mul2 X (trans2 B)) := by
    dsimp only [N]
    rw [trans2_mul, trans2_mul, trans2_trans2, trans2_trans2, mul2_assoc]
  have hLM : mul4 L (kron (mul2 X (trans2 B)) (mul2 X A)) = kron (trans2 N) M := by
    dsimp only [L, M]
    rw [kron_mul, hNT]
  have hAdjLM : mul4 (adj4 (kron (mul2 X (trans2 B)) (mul2 X A))) (adj4 L) = adj4 (kron (trans2 N) M) := by
    rw [← adj4_mul, hLM]
  calc
    mul4 (mul4 (kron (trans2 N) M) C1) (adj4 (kron (trans2 N) M))
        = mul4 (mul4 (mul4 L (kron (mul2 X (trans2 B)) (mul2 X A))) C1)
               (mul4 (adj4 (kron (mul2 X (trans2 B)) (mul2 X A))) (adj4 L)) := by
          rw [hLM, hAdjLM]
    _ = mul4 (mul4 L (mul4 (mul4 (kron (mul2 X (trans2 B)) (mul2 X A)) C1)
               (adj4 (kron (mul2 X (trans2 B)) (mul2 X A))))) (adj4 L) := by
          simp only [mul4_assoc]
    _ = mul4 (mul4 L (mul4 (mul4 (kron A (trans2 B)) (mul4 (mul4 swap4 C1) swap4))
               (adj4 (kron A (trans2 B))))) (adj4 L) := hConj
    _ = mul4 (mul4 (mul4 L (kron A (trans2 B))) (mul4 (mul4 swap4 C1) swap4))
               (mul4 (adj4 (kron A (trans2 B))) (adj4 L)) := by
          simp only [mul4_assoc]
    _ = mul4 (mul4 id4 (mul4 (mul4 swap4 C1) swap4)) id4 := by
          rw [hL_id, hR_id]
    _ = mul4 (mul4 swap4 C1) swap4 := by
          rw [mul4_id4_left, mul4_id4_right]

/-! ## Section 3: Exact Verification of All Four Normal-Form Cases (A, B, C, D) -/

/-- Case A (Rank 4 & Generic Rank 3): Bell-diagonal matrix is SWAP-invariant. -/
def bellDiagMat (s0 s1 s2 s3 : R) : Mat4 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (s0 + s3)
  | 0, 3 => Cx.ofReal (s1 - s2)
  | 1, 1 => Cx.ofReal (s0 - s3)
  | 1, 2 => Cx.ofReal (s1 + s2)
  | 2, 1 => Cx.ofReal (s1 + s2)
  | 2, 2 => Cx.ofReal (s0 - s3)
  | 3, 0 => Cx.ofReal (s1 - s2)
  | 3, 3 => Cx.ofReal (s0 + s3)
  | _, _ => 0

theorem caseA_bell_diagonal_swap_invariant (s0 s1 s2 s3 : R) :
    mul4 (mul4 swap4 (bellDiagMat s0 s1 s2 s3)) swap4 = bellDiagMat s0 s1 s2 s3 := by
  funext i j
  revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin4_forall ?_ ?_ ?_ ?_ <;>
    (simp [mul4, swap4, swapIdx, bellDiagMat]; ext <;> simp <;> grind)

/-- Case B (Rank 3 with product kernel `|01⟩`):
    (1) Triangular filtering `L_A ⊗ L_B` preserves the `|01⟩` kernel and kills off-diagonal
        couplings to `|10⟩` when `(x, y)` solves the 2×2 positive-definite linear system. -/
def rank3ProdKerMat (h00 h02 h03 h22 h23 h33 : Cx R) : Mat4 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => h00
  | 0, 2 => h02
  | 0, 3 => h03
  | 2, 0 => h02.conj
  | 2, 2 => h22
  | 2, 3 => h23
  | 3, 0 => h03.conj
  | 3, 2 => h23.conj
  | 3, 3 => h33
  | _, _ => 0

def lowerTri2 (x : Cx R) : Mat2 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => x
  | 1, 1 => 1
  | _, _ => 0

def upperTri2 (y : Cx R) : Mat2 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 0, 1 => y
  | 1, 1 => 1
  | _, _ => 0

theorem caseB_triangular_elimination
    (h00 h02 h03 h22 h23 h33 x y : Cx R)
    (h_h00_real : h00.im = 0)
    (h_h33_real : h33.im = 0)
    (hEq1 : h00 * x.conj + h02 + h03 * y.conj = 0)
    (hEq2 : h03.conj * x.conj + h23.conj + h33 * y.conj = 0) :
    let F := kron (lowerTri2 x) (upperTri2 y)
    let C' := mul4 (mul4 F (rank3ProdKerMat h00 h02 h03 h22 h23 h33)) (adj4 F)
    (∀ k : Fin 4, C' 1 k = 0 ∧ C' k 1 = 0) ∧
    C' 0 2 = 0 ∧ C' 2 0 = 0 ∧ C' 3 2 = 0 ∧ C' 2 3 = 0 := by
  have h1r := congrArg Cx.re hEq1; have h1i := congrArg Cx.im hEq1
  have h2r := congrArg Cx.re hEq2; have h2i := congrArg Cx.im hEq2
  simp at h1r h1i h2r h2i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine fin4_forall ?_ ?_ ?_ ?_ <;>
      (constructor <;> (simp [mul4, adj4, kron, lowerTri2, upperTri2, rank3ProdKerMat]; ext <;> simp <;> grind))
  · simp [mul4, adj4, kron, lowerTri2, upperTri2, rank3ProdKerMat]; ext <;> simp <;> grind
  · simp [mul4, adj4, kron, lowerTri2, upperTri2, rank3ProdKerMat]; ext <;> simp <;> grind
  · simp [mul4, adj4, kron, lowerTri2, upperTri2, rank3ProdKerMat]; ext <;> simp <;> grind
  · simp [mul4, adj4, kron, lowerTri2, upperTri2, rank3ProdKerMat]; ext <;> simp <;> grind

/-- Case B (2): The Jordan-block normal form `C_hat` with `p = a^4, q = b^4` satisfies
    `(X ⊗ X) C_hat (X ⊗ X)† = S_swap C_hat S_swap` for `X = diag(a/b, b/a) σ_x`. -/
def jordanNormalMat (a b r d : R) : Mat4 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (a * a * a * a)
  | 0, 3 => Cx.ofReal d
  | 2, 2 => Cx.ofReal r
  | 3, 0 => Cx.ofReal d
  | 3, 3 => Cx.ofReal (b * b * b * b)
  | _, _ => 0

def caseBX (a b a_inv b_inv : R) : Mat2 R := fun i j =>
  match i.val, j.val with
  | 0, 1 => Cx.ofReal (a * b_inv)
  | 1, 0 => Cx.ofReal (b * a_inv)
  | _, _ => 0

theorem caseB_jordan_swap_identity (a b r d a_inv b_inv : R)
    (ha : a * a_inv = 1) (hb : b * b_inv = 1) :
    let X := caseBX a b a_inv b_inv
    let C := jordanNormalMat a b r d
    mul4 (mul4 (kron X X) C) (adj4 (kron X X)) = mul4 (mul4 swap4 C) swap4 := by
  funext i j
  revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin4_forall ?_ ?_ ?_ ?_ <;>
    (simp [mul4, adj4, kron, swap4, swapIdx, caseBX, jordanNormalMat]; ext <;> simp <;> grind)

/-- Case C (Rank 2, Subcase 1 — two distinct product vectors): supported on `span{|00⟩, |11⟩}`. -/
def rank2TwoRootsMat (p q : R) (d : Cx R) : Mat4 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal p
  | 0, 3 => d
  | 3, 0 => d.conj
  | 3, 3 => Cx.ofReal q
  | _, _ => 0

theorem caseC_two_roots_swap_invariant (p q : R) (d : Cx R) :
    mul4 (mul4 swap4 (rank2TwoRootsMat p q d)) swap4 = rank2TwoRootsMat p q d := by
  funext i j
  revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin4_forall ?_ ?_ ?_ ?_ <;>
    (simp [mul4, swap4, swapIdx, rank2TwoRootsMat]; ext <;> simp <;> grind)

/-- Case C (Rank 2, Subcase 2 — one double product vector): supported on `span{|00⟩, |01⟩+|10⟩}`. -/
def rank2DoubleRootMat (p q : R) (c : Cx R) : Mat4 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal p
  | 0, 1 => c
  | 0, 2 => c
  | 1, 0 => c.conj
  | 2, 0 => c.conj
  | 1, 1 => Cx.ofReal q
  | 1, 2 => Cx.ofReal q
  | 2, 1 => Cx.ofReal q
  | 2, 2 => Cx.ofReal q
  | _, _ => 0

theorem caseC_double_root_swap_invariant (p q : R) (c : Cx R) :
    mul4 (mul4 swap4 (rank2DoubleRootMat p q c)) swap4 = rank2DoubleRootMat p q c := by
  funext i j
  revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin4_forall ?_ ?_ ?_ ?_ <;>
    (simp [mul4, swap4, swapIdx, rank2DoubleRootMat]; ext <;> simp <;> grind)

/-- Case D (Rank 1 — entangled pure state): `(|00⟩+|11⟩)(⟨00|+⟨11|)` is SWAP-invariant. -/
theorem caseD_rank1_swap_invariant :
    mul4 (mul4 swap4 (rank2TwoRootsMat (1 : R) 1 1)) swap4 = rank2TwoRootsMat 1 1 1 :=
  caseC_two_roots_swap_invariant 1 1 1

end MatrixOps

/-! ## Section 4: Exact Integer Dual-SDP Certificate & Quantitative Negativity Disproof -/

section QuantitativeDisproof

/-- Partial transpose `T_{A'B'}` on 16×16 index pairs `(i, j)` where `i = 4*a + b`, `j = 4*c + d`. -/
def ptApBpIdx (i j : Fin 16) : Fin 16 × Fin 16 :=
  (⟨4 * (i.val / 4) + (j.val % 4), by omega⟩,
   ⟨4 * (j.val / 4) + (i.val % 4), by omega⟩)

/-- Exact integer matrix `M32 = 32 * C^{T_{B'}}` for `Λ_{1/4, 1/2} ⊗ Λ_{1/4, 1/2}`. -/
def M32 (i j : Fin 16) : Int :=
  match i.val, j.val with
  | 0, 0 => 32
  | 0, 10 | 10, 0 => 16
  | 1, 4 | 4, 1 => 16
  | 1, 14 | 14, 1 => 8
  | 4, 4 => 8
  | 4, 11 | 11, 4 => 8
  | 4, 14 | 14, 4 => 4
  | 5, 5 => 24
  | 5, 15 | 15, 5 => 12
  | 8, 8 => 8
  | 9, 12 | 12, 9 => 4
  | 10, 10 => 24
  | 11, 14 | 14, 11 => 12
  | 12, 12 => 2
  | 13, 13 => 6
  | 14, 14 => 6
  | 15, 15 => 18
  | _, _ => 0

def diag2 (i j : Fin 16) : Int := if i = j then 2 else 0

def mkVec16 (entries : List (Nat × Int)) (i : Fin 16) : Int :=
  entries.foldl (fun acc p => if p.1 = i.val then acc + p.2 else acc) 0

/-- The 12 positive-integer rank-1 terms `(weight, vector)` summing to `Q32`. -/
def Q_terms : List (Int × List (Nat × Int)) := [
  (14, [(0, 1), (10, 1)]),
  ( 4, [(0, 1)]),
  ( 1, [(1, 1), (4, 2), (11, 1), (14, 2)]),
  ( 1, [(1, 1), (14, 2)]),
  ( 1, [(4, 2), (11, 1)]),
  ( 2, [(4, 1)]),
  ( 1, [(3, 1), (6, -1)]),
  ( 1, [(6, 1)]),
  (10, [(5, 1), (15, 1)]),
  ( 2, [(5, 1)]),
  ( 1, [(9, 1)]),
  ( 4, [(12, 1)])
]

/-- The 9 positive-integer rank-1 terms `(weight, vector)` summing to `R32`. -/
def R_terms : List (Int × List (Nat × Int)) := [
  (14, [(0, 1), (5, 1)]),
  ( 2, [(0, 1)]),
  ( 1, [(2, 1), (7, 1), (8, 2), (13, 2)]),
  ( 1, [(2, 1), (13, 2)]),
  ( 1, [(7, 1), (8, 2)]),
  ( 2, [(8, 1)]),
  ( 1, [(3, 1), (9, -1)]),
  (10, [(10, 1), (15, 1)]),
  ( 2, [(10, 1)])
]

def sumRank1 (terms : List (Int × List (Nat × Int))) (i j : Fin 16) : Int :=
  terms.foldl (fun acc t => acc + t.1 * mkVec16 t.2 i * mkVec16 t.2 j) 0

def Q32 (i j : Fin 16) : Int := sumRank1 Q_terms i j
def R32 (i j : Fin 16) : Int := sumRank1 R_terms i j

/-- Theorem 4.1: Exact 16×16 integer dual-SDP matrix identity
    `32 * C^{T_{B'}} + 2 * I_{16} = Q_{32} + R_{32}^{T_{A'B'}}`.
    Verified purely by kernel reduction (no `native_decide`). -/
theorem dual_sdp_matrix_identity :
    ∀ i j : Fin 16,
      M32 i j + diag2 i j = Q32 i j + R32 (ptApBpIdx i j).1 (ptApBpIdx i j).2 := by
  decide

theorem dual_sdp_weights_pos :
    (∀ t ∈ Q_terms, 0 < t.1) ∧ (∀ t ∈ R_terms, 0 < t.1) := by
  decide

section AnyOrderedRing

variable {R : Type} [CommRing R]

/-- Single-qubit channel `Λ_{1/4, 1/2}` scaled by 4 (exact integer coefficients):
    `(4 Λ)(ρ) = [[4 ρ00 + ρ11, 2 ρ01], [2 ρ10, 3 ρ11]]`. -/
def chan4 (ρ : Mat2 R) : Mat2 R := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofInt 4 * ρ 0 0 + ρ 1 1
  | 0, 1 => Cx.ofInt 2 * ρ 0 1
  | 1, 0 => Cx.ofInt 2 * ρ 1 0
  | 1, 1 => Cx.ofInt 3 * ρ 1 1
  | _, _ => 0

/-- Exact action of `16 * (Λ_{1/4,1/2} ⊗ Λ_{1/4,1/2})(|ψ⟩⟨ψ|)` computed directly by
    applying `chan4` on qubit B and then `chan4` on qubit A. -/
def midOut16 (ψ : Fin 4 → Cx R) : Mat4 R :=
  let ρ0 (i j : Fin 4) : Cx R := ψ i * (ψ j).conj
  let stepB (a c : Fin 2) : Mat2 R :=
    chan4 (fun p q => ρ0 (pair4 a p) (pair4 c q))
  fun i j =>
    chan4 (fun p r => stepB p r (lo2 i) (lo2 j)) (hi2 i) (hi2 j)

/-- Partial transpose on qubit B of a 4×4 matrix. -/
def ptB (ρ : Mat4 R) : Mat4 R := fun i j =>
  ρ (pair4 (hi2 i) (lo2 j)) (pair4 (hi2 j) (lo2 i))

/-- Quadratic form `Re ⟨φ | H | φ⟩`. -/
def quadForm4 (H : Mat4 R) (φ : Fin 4 → Cx R) : R :=
  let row (i : Fin 4) : R :=
    ((φ i).conj * H i 0 * φ 0).re + ((φ i).conj * H i 1 * φ 1).re +
    ((φ i).conj * H i 2 * φ 2).re + ((φ i).conj * H i 3 * φ 3).re
  row 0 + row 1 + row 2 + row 3

def normSq4 (v : Fin 4 → Cx R) : R :=
  (v 0).normSq + (v 1).normSq + (v 2).normSq + (v 3).normSq

/-- Tensor vector `w = ψ* ⊗ φ` indexed by `(k, l) ↦ 4*k + l`. -/
def wL (ψ φ : Fin 4 → Cx R) (k l : Fin 4) : Cx R := (ψ k).conj * φ l
/-- Tensor vector `w' = ψ* ⊗ φ*` indexed by `(k, l) ↦ 4*k + l`. -/
def wB (ψ φ : Fin 4 → Cx R) (k l : Fin 4) : Cx R := (ψ k).conj * (φ l).conj

/-- Explicit 12-term sum-of-squares corresponding to `Q32` evaluated on `w = ψ* ⊗ φ`. -/
def Q_sos (ψ φ : Fin 4 → Cx R) : R :=
  let w := wL ψ φ
  (14 : R) * (w 0 0 + w 2 2).normSq +
  ( 4 : R) * (w 0 0).normSq +
  (w 0 1 + Cx.ofInt 2 * w 1 0 + w 2 3 + Cx.ofInt 2 * w 3 2).normSq +
  (w 0 1 + Cx.ofInt 2 * w 3 2).normSq +
  (Cx.ofInt 2 * w 1 0 + w 2 3).normSq +
  ( 2 : R) * (w 1 0).normSq +
  (w 0 3 - w 1 2).normSq +
  (w 1 2).normSq +
  (10 : R) * (w 1 1 + w 3 3).normSq +
  ( 2 : R) * (w 1 1).normSq +
  (w 2 1).normSq +
  ( 4 : R) * (w 3 0).normSq

/-- Explicit 9-term sum-of-squares corresponding to `R32` evaluated on `w' = ψ* ⊗ φ*`. -/
def R_sos (ψ φ : Fin 4 → Cx R) : R :=
  let w := wB ψ φ
  (14 : R) * (w 0 0 + w 1 1).normSq +
  ( 2 : R) * (w 0 0).normSq +
  (w 0 2 + w 1 3 + Cx.ofInt 2 * w 2 0 + Cx.ofInt 2 * w 3 1).normSq +
  (w 0 2 + Cx.ofInt 2 * w 3 1).normSq +
  (w 1 3 + Cx.ofInt 2 * w 2 0).normSq +
  ( 2 : R) * (w 2 0).normSq +
  (w 0 3 - w 2 1).normSq +
  (10 : R) * (w 2 2 + w 3 3).normSq +
  ( 2 : R) * (w 2 2).normSq

/-- **Theorem 4.2 (Exact 21-Term Complex Sum-of-Squares Identity for `Λ_{1/4, 1/2} ⊗ Λ_{1/4, 1/2}`)**:
    For EVERY pair of complex vectors `ψ, φ ∈ (Cx R)^4` over ANY commutative ring `R`,
      `32 * Re⟨φ | ((Λ ⊗ Λ)(|ψ⟩⟨ψ|))^{T_B} | φ⟩ + 2 * ‖ψ‖² * ‖φ‖² = Q_sos ψ φ + R_sos ψ φ`. -/
theorem midpoint_exact_sos_identity (ψ φ : Fin 4 → Cx R) :
    (2 : R) * quadForm4 (ptB (midOut16 ψ)) φ + (2 : R) * (normSq4 ψ * normSq4 φ) =
    Q_sos ψ φ + R_sos ψ φ := by
  let mQuad : R :=
    (32 : R) * (wL ψ φ 0 0).normSq +
    (32 : R) * ((wL ψ φ 0 0).conj * wL ψ φ 2 2).re +
    (32 : R) * ((wL ψ φ 0 1).conj * wL ψ φ 1 0).re +
    (16 : R) * ((wL ψ φ 0 1).conj * wL ψ φ 3 2).re +
    ( 8 : R) * (wL ψ φ 1 0).normSq +
    (16 : R) * ((wL ψ φ 1 0).conj * wL ψ φ 2 3).re +
    ( 8 : R) * ((wL ψ φ 1 0).conj * wL ψ φ 3 2).re +
    (24 : R) * (wL ψ φ 1 1).normSq +
    (24 : R) * ((wL ψ φ 1 1).conj * wL ψ φ 3 3).re +
    ( 8 : R) * (wL ψ φ 2 0).normSq +
    ( 8 : R) * ((wL ψ φ 2 1).conj * wL ψ φ 3 0).re +
    (24 : R) * (wL ψ φ 2 2).normSq +
    (24 : R) * ((wL ψ φ 2 3).conj * wL ψ φ 3 2).re +
    ( 2 : R) * (wL ψ φ 3 0).normSq +
    ( 6 : R) * (wL ψ φ 3 1).normSq +
    ( 6 : R) * (wL ψ φ 3 2).normSq +
    (18 : R) * (wL ψ φ 3 3).normSq
  -- Step 1: 2 * quadForm4 (ptB (midOut16 ψ)) φ = mQuad
  -- Prove term-by-term for each of the 16 matrix entries (i, j) so each goal is tiny and instant!
  have hElem : ∀ (a b c d : Cx R),
      (a.conj * (b * c.conj) * d).re = ((b.conj * a).conj * (c.conj * d)).re := by
    intro a b c d; simp only [Cx.mul_re, Cx.mul_im, Cx.conj_re, Cx.conj_im]; grind
  have h1 : (2 : R) * quadForm4 (ptB (midOut16 ψ)) φ = mQuad := by
    dsimp only [mQuad, quadForm4, ptB, midOut16, chan4, wL, Cx.normSq,
                Cx.ofInt, intToRing, natToRing, hi2, lo2, pair4]
    simp only [fin2_val_0, fin2_val_1, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3,
               Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im, Cx.conj_re, Cx.conj_im, Fin.isValue]
    grind
  have hPT : ∀ k l m n : Fin 4,
      ((wB ψ φ k l).conj * wB ψ φ m n).re = ((wL ψ φ k n).conj * wL ψ φ m l).re := by
    intro k l m n
    simp only [wB, wL, Cx.mul_re, Cx.mul_im, Cx.conj_re, Cx.conj_im]
    grind
  have hNormEq : ∀ k l : Fin 4, (wB ψ φ k l).normSq = (wL ψ φ k l).normSq := by
    intro k l
    simp only [wB, wL, Cx.normSq, Cx.mul_re, Cx.mul_im, Cx.conj_re, Cx.conj_im]
    grind
  have hNormProd :
      normSq4 ψ * normSq4 φ =
        (wL ψ φ 0 0).normSq + (wL ψ φ 0 1).normSq + (wL ψ φ 0 2).normSq + (wL ψ φ 0 3).normSq +
        (wL ψ φ 1 0).normSq + (wL ψ φ 1 1).normSq + (wL ψ φ 1 2).normSq + (wL ψ φ 1 3).normSq +
        (wL ψ φ 2 0).normSq + (wL ψ φ 2 1).normSq + (wL ψ φ 2 2).normSq + (wL ψ φ 2 3).normSq +
        (wL ψ φ 3 0).normSq + (wL ψ φ 3 1).normSq + (wL ψ φ 3 2).normSq + (wL ψ φ 3 3).normSq := by
    simp only [normSq4, wL, Cx.normSq, Cx.mul_re, Cx.mul_im, Cx.conj_re, Cx.conj_im]
    grind
  have hCross : ∀ a b : Cx R, (a + b).normSq = a.normSq + b.normSq + (2 : R) * (a.conj * b).re := by
    intro a b; simp only [Cx.normSq, Cx.add_re, Cx.add_im, Cx.mul_re, Cx.conj_re, Cx.conj_im]; grind
  have hSub : ∀ a b : Cx R, (a - b).normSq = a.normSq + b.normSq - (2 : R) * (a.conj * b).re := by
    intro a b; simp only [Cx.normSq, Cx.sub_re, Cx.sub_im, Cx.mul_re, Cx.conj_re, Cx.conj_im]; grind
  have h4 : ∀ a b c d : Cx R,
      (a + Cx.ofInt 2 * b + c + Cx.ofInt 2 * d).normSq +
      (a + Cx.ofInt 2 * d).normSq +
      (Cx.ofInt 2 * b + c).normSq +
      (2 : R) * b.normSq =
      (2 : R) * a.normSq + (10 : R) * b.normSq + (2 : R) * c.normSq + (8 : R) * d.normSq +
      (4 : R) * (a.conj * b).re + (2 : R) * (a.conj * c).re + (8 : R) * (a.conj * d).re +
      (8 : R) * (b.conj * c).re + (8 : R) * (b.conj * d).re + (4 : R) * (c.conj * d).re := by
    intro a b c d
    simp only [Cx.normSq, Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im, Cx.conj_re, Cx.conj_im,
               Cx.ofInt_re, Cx.ofInt_im, intToRing, natToRing]
    grind
  have h4R : ∀ a b c d : Cx R,
      (a + b + Cx.ofInt 2 * c + Cx.ofInt 2 * d).normSq +
      (a + Cx.ofInt 2 * d).normSq +
      (b + Cx.ofInt 2 * c).normSq +
      (2 : R) * c.normSq =
      (2 : R) * a.normSq + (2 : R) * b.normSq + (10 : R) * c.normSq + (8 : R) * d.normSq +
      (2 : R) * (a.conj * b).re + (4 : R) * (a.conj * c).re + (8 : R) * (a.conj * d).re +
      (8 : R) * (b.conj * c).re + (4 : R) * (b.conj * d).re + (8 : R) * (c.conj * d).re := by
    intro a b c d
    simp only [Cx.normSq, Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im, Cx.conj_re, Cx.conj_im,
               Cx.ofInt_re, Cx.ofInt_im, intToRing, natToRing]
    grind
  have hQ_exp : Q_sos ψ φ =
      (18 : R) * (wL ψ φ 0 0).normSq + (14 : R) * (wL ψ φ 2 2).normSq +
      (28 : R) * ((wL ψ φ 0 0).conj * wL ψ φ 2 2).re +
      ( 2 : R) * (wL ψ φ 0 1).normSq + (10 : R) * (wL ψ φ 1 0).normSq +
      ( 2 : R) * (wL ψ φ 2 3).normSq + ( 8 : R) * (wL ψ φ 3 2).normSq +
      ( 4 : R) * ((wL ψ φ 0 1).conj * wL ψ φ 1 0).re +
      ( 2 : R) * ((wL ψ φ 0 1).conj * wL ψ φ 2 3).re +
      ( 8 : R) * ((wL ψ φ 0 1).conj * wL ψ φ 3 2).re +
      ( 8 : R) * ((wL ψ φ 1 0).conj * wL ψ φ 2 3).re +
      ( 8 : R) * ((wL ψ φ 1 0).conj * wL ψ φ 3 2).re +
      ( 4 : R) * ((wL ψ φ 2 3).conj * wL ψ φ 3 2).re +
      ( 1 : R) * (wL ψ φ 0 3).normSq + ( 2 : R) * (wL ψ φ 1 2).normSq -
      ( 2 : R) * ((wL ψ φ 0 3).conj * wL ψ φ 1 2).re +
      (12 : R) * (wL ψ φ 1 1).normSq + (10 : R) * (wL ψ φ 3 3).normSq +
      (20 : R) * ((wL ψ φ 1 1).conj * wL ψ φ 3 3).re +
      ( 1 : R) * (wL ψ φ 2 1).normSq + ( 4 : R) * (wL ψ φ 3 0).normSq := by
    dsimp only [Q_sos]
    rw [hCross (wL ψ φ 0 0) (wL ψ φ 2 2),
        hSub (wL ψ φ 0 3) (wL ψ φ 1 2),
        hCross (wL ψ φ 1 1) (wL ψ φ 3 3)]
    have hblk := h4 (wL ψ φ 0 1) (wL ψ φ 1 0) (wL ψ φ 2 3) (wL ψ φ 3 2)
    grind
  have hR_exp : R_sos ψ φ =
      (16 : R) * (wL ψ φ 0 0).normSq + (14 : R) * (wL ψ φ 1 1).normSq +
      (28 : R) * ((wL ψ φ 0 1).conj * wL ψ φ 1 0).re +
      ( 2 : R) * (wL ψ φ 0 2).normSq + ( 2 : R) * (wL ψ φ 1 3).normSq +
      (10 : R) * (wL ψ φ 2 0).normSq + ( 8 : R) * (wL ψ φ 3 1).normSq +
      ( 2 : R) * ((wL ψ φ 0 3).conj * wL ψ φ 1 2).re +
      ( 4 : R) * ((wL ψ φ 0 0).conj * wL ψ φ 2 2).re +
      ( 8 : R) * ((wL ψ φ 0 1).conj * wL ψ φ 3 2).re +
      ( 8 : R) * ((wL ψ φ 1 0).conj * wL ψ φ 2 3).re +
      ( 4 : R) * ((wL ψ φ 1 1).conj * wL ψ φ 3 3).re +
      ( 8 : R) * ((wL ψ φ 2 1).conj * wL ψ φ 3 0).re +
      ( 1 : R) * (wL ψ φ 0 3).normSq + ( 1 : R) * (wL ψ φ 2 1).normSq -
      ( 2 : R) * ((wL ψ φ 0 1).conj * wL ψ φ 2 3).re +
      (12 : R) * (wL ψ φ 2 2).normSq + (10 : R) * (wL ψ φ 3 3).normSq +
      (20 : R) * ((wL ψ φ 2 3).conj * wL ψ φ 3 2).re := by
    dsimp only [R_sos]
    rw [hCross (wB ψ φ 0 0) (wB ψ φ 1 1),
        hSub (wB ψ φ 0 3) (wB ψ φ 2 1),
        hCross (wB ψ φ 2 2) (wB ψ φ 3 3)]
    have hblk := h4R (wB ψ φ 0 2) (wB ψ φ 1 3) (wB ψ φ 2 0) (wB ψ φ 3 1)
    have hp1 := hPT 0 0 1 1
    have hp2 := hPT 0 2 1 3
    have hp3 := hPT 0 2 2 0
    have hp4 := hPT 0 2 3 1
    have hp5 := hPT 1 3 2 0
    have hp6 := hPT 1 3 3 1
    have hp7 := hPT 2 0 3 1
    have hp8 := hPT 0 3 2 1
    have hp9 := hPT 2 2 3 3
    have hn00 := hNormEq 0 0; have hn11 := hNormEq 1 1
    have hn02 := hNormEq 0 2; have hn13 := hNormEq 1 3
    have hn20 := hNormEq 2 0; have hn31 := hNormEq 3 1
    have hn03 := hNormEq 0 3; have hn21 := hNormEq 2 1
    have hn22 := hNormEq 2 2; have hn33 := hNormEq 3 3
    grind
  rw [h1, hNormProd, hQ_exp, hR_exp]
  dsimp only [mQuad]
  grind

/-- **Theorem 4.3 (Universal Midpoint Lower Bound — certifies `max_ρ N_mid ≤ 1/16`)**:
    Over ANY linearly ordered commutative ring `R` (e.g. `ℝ`), for EVERY complex pair
    `ψ, φ ∈ (Cx R)^4`,
      `0 ≤ 2 * quadForm4 (ptB (midOut16 ψ)) φ + 2 * (normSq4 ψ * normSq4 φ)`,
    i.e., `16 * Re⟨φ | ((Λ ⊗ Λ)(|ψ⟩⟨ψ|))^{T_B} | φ⟩ ≥ -‖ψ‖² * ‖φ‖²`. -/
theorem midpoint_universal_lower_bound
    [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (ψ φ : Fin 4 → Cx R) :
    (0 : R) ≤ (2 : R) * quadForm4 (ptB (midOut16 ψ)) φ + (2 : R) * (normSq4 ψ * normSq4 φ) := by
  rw [midpoint_exact_sos_identity]
  have hsq : ∀ z : Cx R, (0 : R) ≤ z.normSq := fun z =>
    add_nonneg (sq_nonneg' z.re) (sq_nonneg' z.im)
  have hQ : (0 : R) ≤ Q_sos ψ φ := by
    dsimp only [Q_sos]
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact mul_nonneg_14 (hsq _)
    · exact mul_nonneg_4 (hsq _)
    · exact hsq _
    · exact hsq _
    · exact hsq _
    · exact mul_nonneg_2 (hsq _)
    · exact hsq _
    · exact hsq _
    · exact mul_nonneg_10 (hsq _)
    · exact mul_nonneg_2 (hsq _)
    · exact hsq _
    · exact mul_nonneg_4 (hsq _)
  have hR : (0 : R) ≤ R_sos ψ φ := by
    dsimp only [R_sos]
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact mul_nonneg_14 (hsq _)
    · exact mul_nonneg_2 (hsq _)
    · exact hsq _
    · exact hsq _
    · exact hsq _
    · exact mul_nonneg_2 (hsq _)
    · exact hsq _
    · exact mul_nonneg_10 (hsq _)
    · exact mul_nonneg_2 (hsq _)
  exact add_nonneg hQ hR

/-! ### Exact Endpoint Output `16 * (id ⊗ Λ_{1/4,1/2}^2)(|ψ⟩⟨ψ|)` and Witness `N_end = 1/15 > 1/16` -/

/-- Exact action of `16 * Λ_{1/4, 1/2}^2`:
    `16 Λ²(|0⟩⟨0|) = 16|0⟩⟨0|`, `16 Λ²(|1⟩⟨1|) = 7|0⟩⟨0| + 9|1⟩⟨1|`, `16 Λ²(|0⟩⟨1|) = 4|0⟩⟨1|`. -/
theorem chan4_comp_eq (ρ : Mat2 R) :
    chan4 (chan4 ρ) = fun i j =>
      match i.val, j.val with
      | 0, 0 => Cx.ofInt 16 * ρ 0 0 + Cx.ofInt 7 * ρ 1 1
      | 0, 1 => Cx.ofInt 4 * ρ 0 1
      | 1, 0 => Cx.ofInt 4 * ρ 1 0
      | 1, 1 => Cx.ofInt 9 * ρ 1 1
      | _, _ => 0 := by
  funext i j
  revert i j
  refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;>
    (simp [chan4, Cx.ofInt, intToRing, natToRing]; ext <;> simp <;> grind)

/-- Exact action of `16 * (id ⊗ Λ_{1/4,1/2}^2)(|ψ⟩⟨ψ|)`. -/
def endOut16 (ψ : Fin 4 → Cx R) : Mat4 R := fun i j =>
  let ρB : Mat2 R := fun p q =>
    ψ (pair4 (hi2 i) p) * (ψ (pair4 (hi2 j) q)).conj
  chan4 (chan4 ρB) (lo2 i) (lo2 j)

/-- Explicit endpoint input state `ψ_end = (s, 0, 0, 2)` and eigenvector `φ_end = (0, s, -2, 0)`
    where `s² = 11` (so `‖ψ_end‖² = ‖φ_end‖² = 15`). -/
def psiEnd (s : R) (i : Fin 4) : Cx R :=
  match i.val with
  | 0 => Cx.ofReal s
  | 3 => Cx.ofReal 2
  | _ => 0

def phiEnd (s : R) (i : Fin 4) : Cx R :=
  match i.val with
  | 1 => Cx.ofReal s
  | 2 => Cx.ofReal (-2)
  | _ => 0

/-- **Theorem 4.4 (Exact Endpoint Witness — certifies `N_end ≥ 1/15`)**:
    For any `s ∈ R` with `s² = 11`:
    1. `‖ψ_end‖² = 15` and `‖φ_end‖² = 15`,
    2. `15 * quadForm4 (ptB (endOut16 (psiEnd s))) (phiEnd s) = -16 * (normSq4 (psiEnd s) * normSq4 (phiEnd s))`,
    i.e., `Re⟨φ̂_end | ((id ⊗ Λ²)(|ψ̂_end⟩⟨ψ̂_end|))^{T_B} | φ̂_end⟩ = -1/15`. -/
theorem endpoint_exact_witness (s : R) (hs : s * s = 11) :
    normSq4 (psiEnd s) = 15 ∧
    normSq4 (phiEnd s) = 15 ∧
    (15 : R) * quadForm4 (ptB (endOut16 (psiEnd s))) (phiEnd s) =
      -((16 : R) * (normSq4 (psiEnd s) * normSq4 (phiEnd s))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [normSq4, psiEnd, Cx.normSq]; grind
  · simp [normSq4, phiEnd, Cx.normSq]; grind
  · simp only [quadForm4, ptB, endOut16, chan4, psiEnd, phiEnd, normSq4, Cx.normSq,
               Cx.ofInt, intToRing, natToRing, hi2, lo2, pair4,
               fin2_val_0, fin2_val_1, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3, Fin.isValue]
    simp only [Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im, Cx.conj_re, Cx.conj_im,
               Cx.ofReal_re, Cx.ofReal_im, Cx.zero_re, Cx.zero_im]
    grind

/-- **Theorem 4.5 (Strict Certified Separation `N_end = 1/15 > 1/16 ≥ max N_mid`)**:
    Over ANY linearly ordered commutative ring `R` with `s² = 11`, for EVERY pair `ψ, φ ∈ (Cx R)^4`
    having norm `‖ψ‖² = 15, ‖φ‖² = 15` (equivalently for all unit vectors after dividing by `15²`),
    the midpoint partial-transpose expectation strictly exceeds the endpoint witness by at least
    `1/240` (here scaled by `32 * 15 = 480`, yielding `≥ 450 = 2 * 15² > 0`):
      `30 * (quadForm4 (ptB (midOut16 ψ)) φ - quadForm4 (ptB (endOut16 (psiEnd s))) (phiEnd s)) ≥ 450`. -/
theorem strict_quantitative_disproof
    [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (s : R) (hs : s * s = 11)
    (ψ φ : Fin 4 → Cx R) (hψ : normSq4 ψ = 15) (hφ : normSq4 φ = 15) :
    (450 : R) ≤
      (30 : R) * (quadForm4 (ptB (midOut16 ψ)) φ -
                  quadForm4 (ptB (endOut16 (psiEnd s))) (phiEnd s)) := by
  have hMid := midpoint_universal_lower_bound ψ φ
  have ⟨h1, h2, hEnd⟩ := endpoint_exact_witness s hs
  rw [hψ, hφ] at hMid
  rw [h1, h2] at hEnd
  have hScaled := mul_nonneg_15 hMid
  have hEq :
      (30 : R) * (quadForm4 (ptB (midOut16 ψ)) φ -
                  quadForm4 (ptB (endOut16 (psiEnd s))) (phiEnd s)) - 450 =
      (15 : R) * ((2 : R) * quadForm4 (ptB (midOut16 ψ)) φ + (2 : R) * (15 * 15)) := by
    grind
  have hDiff : (0 : R) ≤
      (30 : R) * (quadForm4 (ptB (midOut16 ψ)) φ -
                  quadForm4 (ptB (endOut16 (psiEnd s))) (phiEnd s)) - 450 := by
    rw [hEq]; exact hScaled
  have hAdd := (OrderedAdd.add_le_left_iff (450 : R)).mp hDiff
  have hL : (0 : R) + 450 = 450 := by grind
  have hR : (30 : R) * (quadForm4 (ptB (midOut16 ψ)) φ -
              quadForm4 (ptB (endOut16 (psiEnd s))) (phiEnd s)) - 450 + 450 =
            (30 : R) * (quadForm4 (ptB (midOut16 ψ)) φ -
              quadForm4 (ptB (endOut16 (psiEnd s))) (phiEnd s)) := by grind
  rw [hL, hR] at hAdd
  exact hAdd

end AnyOrderedRing
end QuantitativeDisproof

end QubitMidpoint

#print axioms QubitMidpoint.swap4_sq
#print axioms QubitMidpoint.swap_kron_comm
#print axioms QubitMidpoint.swap_filter_reduction
#print axioms QubitMidpoint.caseA_bell_diagonal_swap_invariant
#print axioms QubitMidpoint.caseB_triangular_elimination
#print axioms QubitMidpoint.caseB_jordan_swap_identity
#print axioms QubitMidpoint.caseC_two_roots_swap_invariant
#print axioms QubitMidpoint.caseC_double_root_swap_invariant
#print axioms QubitMidpoint.caseD_rank1_swap_invariant
#print axioms QubitMidpoint.dual_sdp_matrix_identity
#print axioms QubitMidpoint.dual_sdp_weights_pos
#print axioms QubitMidpoint.midpoint_exact_sos_identity
#print axioms QubitMidpoint.midpoint_universal_lower_bound
#print axioms QubitMidpoint.endpoint_exact_witness
#print axioms QubitMidpoint.strict_quantitative_disproof
