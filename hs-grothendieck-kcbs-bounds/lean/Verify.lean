import Std

/-!
# Machine-Verified Proof of the Rank-One KCBS Pentagon Bound in Arbitrary Dimension
# (Conjecture 2 of Shengjun Wu, arXiv:2611.24604v1, Nov 18, 2026)

Standalone pure Lean 4 (4.36.0, zero external dependencies, zero `sorry`, zero `native_decide`,
standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]` only).

## Mathematical Statement

Let `H` be an arbitrary complex inner product space (of any finite or infinite dimension) over
`Cx K`, where `K` is any linearly ordered commutative field with square roots (in particular `ℝ`,
so `Cx ℝ = ℂ`). Let `v₀, v₁, v₂, v₃, v₄ ∈ H` be five unit vectors forming an orthogonal pentagon:
  `⟨vᵢ, vᵢ₊₁⟩ = 0` for all `i ∈ Fin 5` (indices modulo 5).

Define the rank-one orthogonal projectors `Pᵢ(w) = ⟨vᵢ, w⟩ • vᵢ`, the five chord overlaps
  `zᵢ = |⟨vᵢ, vᵢ₊₂⟩|² ∈ [0, 1]`,
and the chord measurement-order scores
  `Tᵢ = √(zᵢ (1 - zᵢ))`  (proved equal to the operator norm `‖[Pᵢ, Pᵢ₊₂]‖_op`).

**Main Theorems:**
1. `rank_one_commutator_norm_sq_le` & `rank_one_commutator_attained`:
   `‖[P_u, P_v] w‖² ≤ z(1 - z) ‖w‖²` for every `w ∈ H`, with equality at `w = u`.
   Thus `‖[Pᵢ, Pᵢ₊₂]‖_op = √(zᵢ (1 - zᵢ)) = Tᵢ`.
2. `kcbs_pentagon_single_index_bound`: If `k ∈ Fin 5` minimizes `z_k` (i.e. `z_k ≤ z_j` for all `j`),
   then for EVERY unit vector `ψ ∈ H`:
     `∑_{i=0}^4 |⟨vᵢ, ψ⟩|² - 2 ≤ T_{k+2} · T_{k+3}`.
3. `wu_conjecture_2_rank_one`: For EVERY unit vector `ψ ∈ H`:
     `∑_{i=0}^4 |⟨vᵢ, ψ⟩|² - 2 ≤ max_{i ∈ Fin 5} (Tᵢ · T_{i+1})`.
   This resolves the rank-one case of Wu's Conjecture 2 in arbitrary Hilbert space dimension,
   extending the single-index estimate in Eq. (27) of Theorem 10 beyond `ℂ³`.
   Arbitrary higher-rank projectors (`rank(Pᵢ) ≥ 2`) and Open Problem Eq. (20) remain open.
4. `kcbs_optimum_equality`: Exact algebraic scalar identity showing that at `z = (3 - √5) / 2`,
   `T * T = √5 - 2`.
5. `wu_conjecture_2_rank_one_sharp`: Explicit 3D complex inner product space witness (`Vec3 K`,
   modeling `ℂ³`) with five real unit vectors `kcbsVec 0, ..., kcbsVec 4` and unit state
   `kcbsPsi = e₃` satisfying adjacent orthogonality and attaining exact equality
   `∑ |⟨vᵢ, ψ⟩|² - 2 = √5 - 2 = max_i (Tᵢ · T_{i+1})`.
-/

set_option autoImplicit false

open Lean.Grind Std Classical

namespace PentagonKCBS

/-! ## Section 1: Real Square-Root Ordered Field & Helper Lemmas -/

/-- A linearly ordered commutative field equipped with a nonnegative square root
    on nonnegative elements (modeled by `ℝ` and any real closed field). -/
class RealSqrtField (K : Type) extends Field K, LE K, LT K, LawfulOrderLT K, IsLinearOrder K, OrderedRing K where
  sqrt : K → K
  sqrt_nonneg : ∀ x : K, 0 ≤ sqrt x
  sq_sqrt : ∀ {x : K}, 0 ≤ x → sqrt x * sqrt x = x

section FieldHelpers

variable {K : Type} [RealSqrtField K]

theorem mul_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  OrderedRing.mul_pos ha hb

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  rcases Std.IsLinearOrder.le_total 0 a with h | h
  · exact mul_nonneg h h
  · have : a * a = (-a) * (-a) := by grind
    rw [this]; exact mul_nonneg (by grind) (by grind)

theorem sq_pos_of_pos {a : K} (ha : 0 < a) : 0 < a * a :=
  mul_pos ha ha

theorem inv_pos_of_pos {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  have hne : a ≠ 0 := by grind
  have hmul : a * a⁻¹ = 1 := Field.mul_inv_cancel hne
  rcases Std.IsLinearOrder.le_total (a⁻¹) 0 with h | h
  · have hle : a * a⁻¹ ≤ 0 := by
      have : 0 ≤ a * (-a⁻¹) := mul_nonneg (by grind) (by grind)
      grind
    have h1 : (0 : K) < 1 := OrderedRing.zero_lt_one
    grind
  · have hinvne : a⁻¹ ≠ 0 := by
      intro hz
      rw [hz] at hmul
      have h1 : (0 : K) < 1 := OrderedRing.zero_lt_one
      grind
    grind

theorem inv_nonneg_of_pos {a : K} (ha : 0 < a) : 0 ≤ a⁻¹ := by
  have := inv_pos_of_pos ha; grind

theorem div_pos_of_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have : a / b = a * b⁻¹ := Field.div_eq_mul_inv a b
  rw [this]; exact mul_pos ha (inv_pos_of_pos hb)

theorem div_nonneg_of_nonneg_pos {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have : a / b = a * b⁻¹ := Field.div_eq_mul_inv a b
  rw [this]; exact mul_nonneg ha (inv_nonneg_of_pos hb)

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have : 0 ≤ c * (b - a) := mul_nonneg hc (by grind)
  grind

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have : 0 ≤ (b - a) * c := mul_nonneg (by grind) hc
  grind

theorem mul_le_mul_of_nonneg {a b c d : K} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ a) (hd : 0 ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ a * d := mul_le_mul_of_nonneg_left hcd ha
  have h2 : a * d ≤ b * d := mul_le_mul_of_nonneg_right hab hd
  grind

theorem le_of_mul_le_mul_left {a b c : K} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have hinv := inv_pos_of_pos hc
  have hne : c ≠ 0 := by grind
  have h1 : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := mul_le_mul_of_nonneg_left h (by grind)
  have hl : c⁻¹ * (c * a) = a := by
    have := Field.mul_inv_cancel hne
    grind
  have hr : c⁻¹ * (c * b) = b := by
    have := Field.mul_inv_cancel hne
    grind
  grind

theorem le_of_sq_le_sq {a b : K} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  rcases Std.IsLinearOrder.le_total a b with hle | hge
  · exact hle
  · rcases Std.IsLinearOrder.le_total a 0 with ha0 | ha0
    · grind
    · have : (a - b) * (a + b) = a * a - b * b := by grind
      have hpos : 0 ≤ (a - b) * (a + b) := mul_nonneg (by grind) (by grind)
      have heq : (a - b) * (a + b) = 0 := by grind
      rcases Std.IsLinearOrder.le_total a b with hle2 | _
      · exact hle2
      · by_cases hlt : b < a
        · have : 0 < (a - b) * (a + b) := mul_pos (by grind) (by grind)
          grind
        · grind

theorem sqrt_zero : RealSqrtField.sqrt (0 : K) = 0 := by
  have h1 : RealSqrtField.sqrt (0 : K) * RealSqrtField.sqrt (0 : K) = 0 :=
    RealSqrtField.sq_sqrt (by grind)
  have h2 : 0 ≤ RealSqrtField.sqrt (0 : K) := RealSqrtField.sqrt_nonneg 0
  exact le_antisymm (le_of_sq_le_sq (by grind) (by grind)) h2

theorem sqrt_one : RealSqrtField.sqrt (1 : K) = 1 := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h1 : RealSqrtField.sqrt (1 : K) * RealSqrtField.sqrt (1 : K) = 1 :=
    RealSqrtField.sq_sqrt (by grind)
  have h2 : 0 ≤ RealSqrtField.sqrt (1 : K) := RealSqrtField.sqrt_nonneg 1
  have hle : RealSqrtField.sqrt (1 : K) ≤ 1 := le_of_sq_le_sq (by grind) (by grind)
  have hge : 1 ≤ RealSqrtField.sqrt (1 : K) := le_of_sq_le_sq h2 (by grind)
  exact le_antisymm hle hge

theorem sqrt_sq {a : K} (ha : 0 ≤ a) : RealSqrtField.sqrt (a * a) = a := by
  have h1 : RealSqrtField.sqrt (a * a) * RealSqrtField.sqrt (a * a) = a * a :=
    RealSqrtField.sq_sqrt (sq_nonneg a)
  have h2 : 0 ≤ RealSqrtField.sqrt (a * a) := RealSqrtField.sqrt_nonneg (a * a)
  exact le_antisymm (le_of_sq_le_sq ha (by grind)) (le_of_sq_le_sq h2 (by grind))

theorem sqrt_mul {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    RealSqrtField.sqrt (a * b) = RealSqrtField.sqrt a * RealSqrtField.sqrt b := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hl : RealSqrtField.sqrt (a * b) * RealSqrtField.sqrt (a * b) = a * b :=
    RealSqrtField.sq_sqrt hab
  have hr : (RealSqrtField.sqrt a * RealSqrtField.sqrt b) *
      (RealSqrtField.sqrt a * RealSqrtField.sqrt b) = a * b := by
    have hsa := RealSqrtField.sq_sqrt ha
    have hsb := RealSqrtField.sq_sqrt hb
    grind
  have hnn1 : 0 ≤ RealSqrtField.sqrt (a * b) := RealSqrtField.sqrt_nonneg (a * b)
  have hnn2 : 0 ≤ RealSqrtField.sqrt a * RealSqrtField.sqrt b :=
    mul_nonneg (RealSqrtField.sqrt_nonneg a) (RealSqrtField.sqrt_nonneg b)
  exact le_antisymm (le_of_sq_le_sq hnn2 (by grind)) (le_of_sq_le_sq hnn1 (by grind))

theorem sqrt_pos_of_pos {a : K} (ha : 0 < a) : 0 < RealSqrtField.sqrt a := by
  have hnn := RealSqrtField.sqrt_nonneg a
  have hsq := RealSqrtField.sq_sqrt (show 0 ≤ a by grind)
  have hne : RealSqrtField.sqrt a ≠ 0 := by
    intro hz; rw [hz] at hsq; grind
  grind

theorem sqrt_le_sqrt {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) :
    RealSqrtField.sqrt a ≤ RealSqrtField.sqrt b := by
  have hsqa := RealSqrtField.sq_sqrt ha
  have hsqb := RealSqrtField.sq_sqrt (show 0 ≤ b by grind)
  exact le_of_sq_le_sq (RealSqrtField.sqrt_nonneg b) (by grind)

theorem am_gm_two {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * RealSqrtField.sqrt (a * b) ≤ a + b := by
  have hsq : 0 ≤ (RealSqrtField.sqrt a - RealSqrtField.sqrt b) *
      (RealSqrtField.sqrt a - RealSqrtField.sqrt b) := sq_nonneg _
  have hsa := RealSqrtField.sq_sqrt ha
  have hsb := RealSqrtField.sq_sqrt hb
  have hmul := sqrt_mul ha hb
  grind

theorem two_mul_le_add_sq (a b : K) : 2 * (a * b) ≤ a * a + b * b := by
  have := sq_nonneg (a - b); grind

end FieldHelpers

/-! ## Section 2: Complex Numbers & Arbitrary-Dimension Complex Inner Product Space -/

/-- Complex numbers `K[i]` over a `RealSqrtField K`. -/
structure Cx (K : Type) where
  re : K
  im : K

namespace Cx

variable {K : Type} [RealSqrtField K]

def zero : Cx K := ⟨0, 0⟩
def one : Cx K := ⟨1, 0⟩
def ofReal (r : K) : Cx K := ⟨r, 0⟩
def add (z w : Cx K) : Cx K := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : Cx K) : Cx K := ⟨-z.re, -z.im⟩
def sub (z w : Cx K) : Cx K := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : Cx K) : Cx K := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : Cx K) : Cx K := ⟨z.re, -z.im⟩
def normSq (z : Cx K) : K := z.re * z.re + z.im * z.im
def abs (z : Cx K) : K := RealSqrtField.sqrt (normSq z)

instance : Zero (Cx K) := ⟨zero⟩
instance : One (Cx K) := ⟨one⟩
instance : Add (Cx K) := ⟨add⟩
instance : Neg (Cx K) := ⟨neg⟩
instance : Sub (Cx K) := ⟨sub⟩
instance : Mul (Cx K) := ⟨mul⟩

@[simp] theorem zero_re : (0 : Cx K).re = 0 := rfl
@[simp] theorem zero_im : (0 : Cx K).im = 0 := rfl
@[simp] theorem one_re : (1 : Cx K).re = 1 := rfl
@[simp] theorem one_im : (1 : Cx K).im = 0 := rfl
@[simp] theorem ofReal_re (r : K) : (ofReal r).re = r := rfl
@[simp] theorem ofReal_im (r : K) : (ofReal r).im = 0 := rfl
@[simp] theorem add_re (z w : Cx K) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : Cx K) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : Cx K) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Cx K) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : Cx K) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : Cx K) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : Cx K) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : Cx K) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem conj_re (z : Cx K) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : Cx K) : (conj z).im = -z.im := rfl
@[simp] theorem normSq_def (z : Cx K) : normSq z = z.re * z.re + z.im * z.im := rfl

omit [RealSqrtField K] in
theorem ext {z w : Cx K} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

theorem normSq_nonneg (z : Cx K) : 0 ≤ normSq z := by
  unfold normSq
  have h1 := sq_nonneg z.re
  have h2 := sq_nonneg z.im
  grind

theorem normSq_conj (z : Cx K) : normSq (conj z) = normSq z := by
  simp; grind

theorem normSq_mul (z w : Cx K) : normSq (z * w) = normSq z * normSq w := by
  simp; grind

theorem re_le_abs (z : Cx K) : z.re ≤ abs z := by
  unfold abs
  apply le_of_sq_le_sq (RealSqrtField.sqrt_nonneg _)
  rw [RealSqrtField.sq_sqrt (normSq_nonneg z)]
  have := sq_nonneg z.im
  simp; grind

theorem re_mul_le_abs_mul (z w : Cx K) : (z * w).re ≤ abs z * abs w := by
  have h1 : (z * w).re ≤ abs (z * w) := re_le_abs (z * w)
  have h2 : abs (z * w) = abs z * abs w := by
    unfold abs
    rw [normSq_mul, sqrt_mul (normSq_nonneg z) (normSq_nonneg w)]
  grind

theorem abs_conj (z : Cx K) : abs (conj z) = abs z := by
  unfold abs; rw [normSq_conj]

theorem sq_abs (z : Cx K) : abs z * abs z = normSq z :=
  RealSqrtField.sq_sqrt (normSq_nonneg z)

theorem eq_zero_of_normSq_eq_zero {z : Cx K} (h : normSq z = 0) : z = 0 := by
  unfold normSq at h
  have hr := sq_nonneg z.re
  have hi := sq_nonneg z.im
  have hre0 : z.re = 0 := by
    by_cases hz : z.re = 0
    · exact hz
    · rcases Std.IsLinearOrder.le_total 0 z.re with hp | hn
      · have : 0 < z.re * z.re := sq_pos_of_pos (by grind); grind
      · have : 0 < (-z.re) * (-z.re) := sq_pos_of_pos (by grind); grind
  have him0 : z.im = 0 := by
    by_cases hz : z.im = 0
    · exact hz
    · rcases Std.IsLinearOrder.le_total 0 z.im with hp | hn
      · have : 0 < z.im * z.im := sq_pos_of_pos (by grind); grind
      · have : 0 < (-z.im) * (-z.im) := sq_pos_of_pos (by grind); grind
  exact ext hre0 him0

/-- Normalized phase `z / |z|` when `z ≠ 0`, and `1` when `z = 0`. -/
noncomputable def unitPhase (z : Cx K) : Cx K :=
  if normSq z = 0 then one else ⟨z.re / abs z, z.im / abs z⟩

theorem normSq_unitPhase (z : Cx K) : normSq (unitPhase z) = 1 := by
  unfold unitPhase
  split
  · simp [one]; grind
  · rename_i hne
    have hpos : 0 < normSq z := by have := normSq_nonneg z; grind
    have ha : 0 < abs z := sqrt_pos_of_pos hpos
    have hane : abs z ≠ 0 := by grind
    have hsq : abs z * abs z = normSq z := sq_abs z
    have hmul := Field.mul_inv_cancel hane
    simp only [normSq_def] at hsq ⊢
    have hr : z.re / abs z = z.re * (abs z)⁻¹ := Field.div_eq_mul_inv _ _
    have hi : z.im / abs z = z.im * (abs z)⁻¹ := Field.div_eq_mul_inv _ _
    rw [hr, hi]
    grind

theorem conj_unitPhase_mul (z : Cx K) : (conj (unitPhase z) * z) = ofReal (abs z) := by
  unfold unitPhase
  split
  · rename_i hz
    have h0 := eq_zero_of_normSq_eq_zero hz
    have habs : abs z = 0 := by unfold abs; rw [hz]; exact sqrt_zero
    rw [habs, h0]
    apply ext <;> simp [one] <;> grind
  · rename_i hne
    have hpos : 0 < normSq z := by have := normSq_nonneg z; grind
    have ha : 0 < abs z := sqrt_pos_of_pos hpos
    have hane : abs z ≠ 0 := by grind
    have hsq : abs z * abs z = normSq z := sq_abs z
    have hmul := Field.mul_inv_cancel hane
    have hr : z.re / abs z = z.re * (abs z)⁻¹ := Field.div_eq_mul_inv _ _
    have hi : z.im / abs z = z.im * (abs z)⁻¹ := Field.div_eq_mul_inv _ _
    simp only [normSq_def] at hsq
    apply ext
    · simp only [mul_re, conj_re, conj_im, ofReal_re]; rw [hr, hi]; grind
    · simp only [mul_im, conj_re, conj_im, ofReal_im]; rw [hr, hi]; grind

end Cx

/-- Abstract complex inner product space (of arbitrary finite or infinite dimension) over `Cx K`,
    linear in the second argument and conjugate-linear in the first (physics bra-ket convention). -/
class ComplexInnerSpace (K : Type) [RealSqrtField K] (H : Type) where
  zero : H
  add : H → H → H
  smul : Cx K → H → H
  ip : H → H → Cx K
  ip_conj_symm : ∀ x y : H, ip y x = Cx.conj (ip x y)
  ip_add_right : ∀ x y z : H, ip x (add y z) = ip x y + ip x z
  ip_smul_right : ∀ (c : Cx K) (x y : H), ip x (smul c y) = c * ip x y
  ip_self_nonneg : ∀ x : H, 0 ≤ (ip x x).re
  ip_self_im : ∀ x : H, (ip x x).im = 0

section InnerSpaceLemmas

variable {K : Type} [RealSqrtField K] {H : Type} [ComplexInnerSpace K H]

abbrev hadd (x y : H) : H := ComplexInnerSpace.add (K := K) x y
abbrev hsmul (c : Cx K) (x : H) : H := ComplexInnerSpace.smul (K := K) c x
abbrev hip (x y : H) : Cx K := ComplexInnerSpace.ip (K := K) x y
abbrev hnormSq (x : H) : K := (hip (K := K) x x).re

theorem hip_conj_symm (x y : H) : hip (K := K) y x = Cx.conj (hip (K := K) x y) :=
  ComplexInnerSpace.ip_conj_symm (K := K) x y

theorem hip_add_right (x y z : H) : hip (K := K) x (hadd (K := K) y z) =
    hip (K := K) x y + hip (K := K) x z :=
  ComplexInnerSpace.ip_add_right (K := K) x y z

theorem hip_smul_right (c : Cx K) (x y : H) :
    hip (K := K) x (hsmul (K := K) c y) = c * hip (K := K) x y :=
  ComplexInnerSpace.ip_smul_right (K := K) c x y

theorem hip_add_left (x y z : H) : hip (K := K) (hadd (K := K) x y) z =
    hip (K := K) x z + hip (K := K) y z := by
  rw [hip_conj_symm (K := K) z (hadd (K := K) x y), hip_add_right,
      hip_conj_symm (K := K) z x, hip_conj_symm (K := K) z y]
  apply Cx.ext <;> simp <;> grind

theorem hip_smul_left (c : Cx K) (x y : H) :
    hip (K := K) (hsmul (K := K) c x) y = Cx.conj c * hip (K := K) x y := by
  rw [hip_conj_symm (K := K) y (hsmul (K := K) c x), hip_smul_right, hip_conj_symm (K := K) y x]
  apply Cx.ext <;> simp <;> grind

/-- Exact expansion of `‖a • x + b • y‖²` in any complex inner product space. -/
theorem normSq_lincomb2 (a b : Cx K) (x y : H) :
    hnormSq (K := K) (hadd (K := K) (hsmul (K := K) a x) (hsmul (K := K) b y)) =
    Cx.normSq a * hnormSq (K := K) x + Cx.normSq b * hnormSq (K := K) y +
    2 * (Cx.conj a * b * hip (K := K) x y).re := by
  unfold hnormSq
  simp only [hip_add_left, hip_add_right, hip_smul_left, hip_smul_right]
  rw [hip_conj_symm (K := K) x y]
  have hix := ComplexInnerSpace.ip_self_im (K := K) x
  have hiy := ComplexInnerSpace.ip_self_im (K := K) y
  simp; grind

/-- Cauchy–Schwarz inequality in an arbitrary complex inner product space. -/
theorem cauchy_schwarz (x y : H) :
    Cx.normSq (hip (K := K) x y) ≤ hnormSq (K := K) x * hnormSq (K := K) y := by
  have hx := ComplexInnerSpace.ip_self_nonneg (K := K) x
  have hy := ComplexInnerSpace.ip_self_nonneg (K := K) y
  by_cases hx0 : hnormSq (K := K) x = 0
  · by_cases hz0 : Cx.normSq (hip (K := K) x y) = 0
    · rw [hz0, hx0]; grind
    · let t2 : K := (hnormSq (K := K) y + 1) / Cx.normSq (hip (K := K) x y)
      have hnn2 := ComplexInnerSpace.ip_self_nonneg (K := K)
        (hadd (K := K) (hsmul (K := K) (Cx.ofReal t2 * hip (K := K) x y) x)
                       (hsmul (K := K) (Cx.ofReal (-1)) y))
      have hexp2 := normSq_lincomb2 (K := K) (Cx.ofReal t2 * hip (K := K) x y) (Cx.ofReal (-1)) x y
      have hre : (Cx.conj (Cx.ofReal t2 * hip (K := K) x y) * Cx.ofReal (-1) * hip (K := K) x y).re =
          -(t2 * Cx.normSq (hip (K := K) x y)) := by simp; grind
      have ht2 : t2 * Cx.normSq (hip (K := K) x y) = hnormSq (K := K) y + 1 := by
        show ((hnormSq (K := K) y + 1) / Cx.normSq (hip (K := K) x y)) * Cx.normSq (hip (K := K) x y) = _
        rw [Field.div_eq_mul_inv]
        have := Field.mul_inv_cancel hz0
        grind
      have hns1 : Cx.normSq (Cx.ofReal (-1 : K)) = 1 := by simp; grind
      rw [hx0, hns1, hre, ht2] at hexp2
      have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
      unfold hnormSq at hexp2; grind
  · have hxpos : 0 < hnormSq (K := K) x := by grind
    have hnn := ComplexInnerSpace.ip_self_nonneg (K := K)
      (hadd (K := K) (hsmul (K := K) (hip (K := K) x y) x)
                     (hsmul (K := K) (Cx.ofReal (-(hnormSq (K := K) x))) y))
    have hexp := normSq_lincomb2 (K := K) (hip (K := K) x y) (Cx.ofReal (-(hnormSq (K := K) x))) x y
    have h1 : Cx.normSq (Cx.ofReal (-(hnormSq (K := K) x))) = hnormSq (K := K) x * hnormSq (K := K) x := by
      simp; grind
    have h2 : (Cx.conj (hip (K := K) x y) * Cx.ofReal (-(hnormSq (K := K) x)) * hip (K := K) x y).re =
        -(hnormSq (K := K) x * Cx.normSq (hip (K := K) x y)) := by simp; grind
    rw [h1, h2] at hexp
    have hmul : hnormSq (K := K) x * Cx.normSq (hip (K := K) x y) ≤
        hnormSq (K := K) x * (hnormSq (K := K) x * hnormSq (K := K) y) := by
      unfold hnormSq at hexp hnn ⊢; grind
    exact le_of_mul_le_mul_left hxpos hmul

/-- **Four-Vector Principal Minor Lemma**:
    If `u₁, u₂, u₃, u₄` are unit vectors in `H` with `⟨u₁, u₃⟩ = ⟨u₁, u₄⟩ = ⟨u₂, u₄⟩ = 0`, then
      `(1 - |⟨u₁, u₂⟩|²)(1 - |⟨u₃, u₄⟩|²) - |⟨u₂, u₃⟩|² ≥ 0`. -/
theorem four_vector_minor (u1 u2 u3 u4 : H)
    (h1 : hnormSq (K := K) u1 = 1) (h2 : hnormSq (K := K) u2 = 1)
    (h3 : hnormSq (K := K) u3 = 1) (h4 : hnormSq (K := K) u4 = 1)
    (h13 : hip (K := K) u1 u3 = 0) (h14 : hip (K := K) u1 u4 = 0)
    (h24 : hip (K := K) u2 u4 = 0) :
    0 ≤ (1 - Cx.normSq (hip (K := K) u1 u2)) * (1 - Cx.normSq (hip (K := K) u3 u4)) -
        Cx.normSq (hip (K := K) u2 u3) := by
  let w2 : H := hadd (K := K) (hsmul (K := K) 1 u2) (hsmul (K := K) (-(hip (K := K) u1 u2)) u1)
  let w3 : H := hadd (K := K) (hsmul (K := K) 1 u3) (hsmul (K := K) (-(hip (K := K) u4 u3)) u4)
  have hw2 : hnormSq (K := K) w2 = 1 - Cx.normSq (hip (K := K) u1 u2) := by
    have hexp := normSq_lincomb2 (K := K) (1 : Cx K) (-(hip (K := K) u1 u2)) u2 u1
    rw [h1, h2, hip_conj_symm (K := K) u1 u2] at hexp
    rw [hexp]; simp; grind
  have hw3 : hnormSq (K := K) w3 = 1 - Cx.normSq (hip (K := K) u3 u4) := by
    have hexp := normSq_lincomb2 (K := K) (1 : Cx K) (-(hip (K := K) u4 u3)) u3 u4
    rw [hexp, h3, h4, hip_conj_symm (K := K) u3 u4]
    simp; grind
  have hip23 : hip (K := K) w2 w3 = hip (K := K) u2 u3 := by
    show hip (K := K) (hadd (K := K) (hsmul (K := K) 1 u2) (hsmul (K := K) (-(hip (K := K) u1 u2)) u1))
                      (hadd (K := K) (hsmul (K := K) 1 u3) (hsmul (K := K) (-(hip (K := K) u4 u3)) u4)) = _
    simp only [hip_add_left, hip_add_right, hip_smul_left, hip_smul_right, h13, h14, h24]
    apply Cx.ext <;> simp <;> grind
  have hcs := cauchy_schwarz (K := K) w2 w3
  rw [hw2, hw3, hip23] at hcs
  grind

/-- Rank-one projector action `P_u(w) = ⟨u, w⟩ • u`. -/
def projAct (u w : H) : H := hsmul (K := K) (hip (K := K) u w) u

/-- Commutator action `[P_u, P_v](w) = P_u(P_v(w)) - P_v(P_u(w))`. -/
def commAct (u v w : H) : H :=
  hadd (K := K) (projAct (K := K) u (projAct (K := K) v w))
                (hsmul (K := K) (Cx.ofReal (-1)) (projAct (K := K) v (projAct (K := K) u w)))

/-- **Rank-One Commutator Order Score Formula**:
    For unit vectors `u, v ∈ H` with `z = |⟨u, v⟩|²`, the commutator `[P_u, P_v]` satisfies:
    `‖[P_u, P_v] w‖² ≤ z (1 - z) ‖w‖²` for every `w ∈ H`. -/
theorem rank_one_commutator_norm_sq_le (u v w : H)
    (hu : hnormSq (K := K) u = 1) (hv : hnormSq (K := K) v = 1) :
    hnormSq (K := K) (commAct (K := K) u v w) ≤
    Cx.normSq (hip (K := K) u v) * (1 - Cx.normSq (hip (K := K) u v)) * hnormSq (K := K) w := by
  let a : Cx K := hip (K := K) u w
  let b : Cx K := hip (K := K) v w
  let g : Cx K := hip (K := K) u v
  have hcomm : hnormSq (K := K) (commAct (K := K) u v w) =
      Cx.normSq g * (Cx.normSq a + Cx.normSq b - 2 * (Cx.conj a * g * b).re) := by
    unfold commAct projAct hnormSq
    simp only [hip_add_left, hip_add_right, hip_smul_left, hip_smul_right]
    rw [hip_conj_symm (K := K) u v]
    have hiu := ComplexInnerSpace.ip_self_im (K := K) u
    have hiv := ComplexInnerSpace.ip_self_im (K := K) v
    have hu_re : (hip (K := K) u u).re = 1 := hu
    have hv_re : (hip (K := K) v v).re = 1 := hv
    simp; grind
  rw [hcomm]
  let z : K := Cx.normSq g
  have hz_le1 : z ≤ 1 := by
    have hcs := cauchy_schwarz (K := K) u v
    rw [hu, hv] at hcs; grind
  have hz_nn : 0 ≤ z := Cx.normSq_nonneg g
  have hmain : Cx.normSq a + Cx.normSq b - 2 * (Cx.conj a * g * b).re ≤ (1 - z) * hnormSq (K := K) w := by
    by_cases hz1 : z = 1
    · let d : H := hadd (K := K) (hsmul (K := K) 1 u) (hsmul (K := K) (-(Cx.conj g)) v)
      have hd0 : hnormSq (K := K) d = 0 := by
        have hexp := normSq_lincomb2 (K := K) (1 : Cx K) (-(Cx.conj g)) u v
        rw [hu, hv] at hexp
        have hz1' : g.re * g.re + g.im * g.im = 1 := hz1
        rw [hexp]; simp; grind
      have hip_dw : hip (K := K) d w = a - g * b := by
        show hip (K := K) (hadd (K := K) (hsmul (K := K) 1 u) (hsmul (K := K) (-(Cx.conj g)) v)) w = _
        rw [hip_add_left, hip_smul_left, hip_smul_left]
        apply Cx.ext <;> simp <;> grind
      have hcs := cauchy_schwarz (K := K) d w
      rw [hd0, hip_dw] at hcs
      have hns : Cx.normSq (a - g * b) = Cx.normSq a + z * Cx.normSq b - 2 * (Cx.conj a * g * b).re := by
        simp [z]; grind
      rw [hns, hz1] at hcs
      grind
    · have h1mz_pos : 0 < 1 - z := by grind
      let α : Cx K := a - g * b
      let β : Cx K := b - Cx.conj g * a
      let p : H := hadd (K := K) (hsmul (K := K) α u) (hsmul (K := K) β v)
      let res : H := hadd (K := K) (hsmul (K := K) (Cx.ofReal (1 - z)) w) (hsmul (K := K) (Cx.ofReal (-1)) p)
      have hp_norm : hnormSq (K := K) p =
          (1 - z) * (Cx.normSq a + Cx.normSq b - 2 * (Cx.conj a * g * b).re) := by
        have hexp := normSq_lincomb2 (K := K) α β u v
        rw [hu, hv] at hexp
        rw [hexp]; simp [α, β, z]; grind
      have hip_wp : hip (K := K) w p =
          Cx.ofReal (Cx.normSq a + Cx.normSq b - 2 * (Cx.conj a * g * b).re) := by
        show hip (K := K) w (hadd (K := K) (hsmul (K := K) α u) (hsmul (K := K) β v)) = _
        rw [hip_add_right, hip_smul_right, hip_smul_right,
            hip_conj_symm (K := K) u w, hip_conj_symm (K := K) v w]
        apply Cx.ext <;> simp [α, β] <;> grind
      have hnn := ComplexInnerSpace.ip_self_nonneg (K := K) res
      have hexp := normSq_lincomb2 (K := K) (Cx.ofReal (1 - z)) (Cx.ofReal (-1)) w p
      rw [hp_norm, hip_wp] at hexp
      have hre_res : hnormSq (K := K) res =
          (1 - z) * ((1 - z) * hnormSq (K := K) w - (Cx.normSq a + Cx.normSq b - 2 * (Cx.conj a * g * b).re)) := by
        have hexp' : hnormSq (K := K) res = _ := hexp
        rw [hexp']; simp [z]; grind
      have hmul : (1 - z) * (Cx.normSq a + Cx.normSq b - 2 * (Cx.conj a * g * b).re) ≤
          (1 - z) * ((1 - z) * hnormSq (K := K) w) := by
        have : 0 ≤ hnormSq (K := K) res := hnn
        rw [hre_res] at this; grind
      exact le_of_mul_le_mul_left h1mz_pos hmul
  have := mul_le_mul_of_nonneg_left hmain hz_nn
  grind

/-- Attainment of the operator norm `‖[P_u, P_v] u‖² = z (1 - z)` at `w = u`. -/
theorem rank_one_commutator_attained (u v : H)
    (hu : hnormSq (K := K) u = 1) (hv : hnormSq (K := K) v = 1) :
    hnormSq (K := K) (commAct (K := K) u v u) =
    Cx.normSq (hip (K := K) u v) * (1 - Cx.normSq (hip (K := K) u v)) := by
  unfold commAct projAct hnormSq
  simp only [hip_add_left, hip_add_right, hip_smul_left, hip_smul_right]
  rw [hip_conj_symm (K := K) u v]
  have hiu := ComplexInnerSpace.ip_self_im (K := K) u
  have hiv := ComplexInnerSpace.ip_self_im (K := K) v
  have hu_re : (hip (K := K) u u).re = 1 := hu
  have hv_re : (hip (K := K) v v).re = 1 := hv
  simp; grind

end InnerSpaceLemmas

/-! ## Section 3: Core 5-Cycle Characteristic Polynomial Theorem (`p(1 + T) ≥ 0`) -/

section FiveCyclePoly

variable {K : Type} [RealSqrtField K]

/-- Characteristic polynomial of the weighted 5-cycle adjacency matrix `H₀` at `λ`:
    `charPoly5 λ x₁ x₂ x₃ x₄ x₅ = λ⁵ - S₁ λ³ + S₂ λ - 2 √(x₁ x₂ x₃ x₄ x₅)`. -/
def charPoly5 (lam x1 x2 x3 x4 x5 : K) : K :=
  let S1 := x1 + x2 + x3 + x4 + x5
  let S2 := x1 * x3 + x2 * x4 + x3 * x5 + x4 * x1 + x5 * x2
  let P := RealSqrtField.sqrt (x1 * x2 * x3 * x4 * x5)
  lam * lam * lam * lam * lam - S1 * (lam * lam * lam) + S2 * lam - 2 * P

/-- Vertex 0 `(x₃, x₄) = (0, 0)` nonnegativity. -/
theorem vertex0_nonneg {u v x1 : K}
    (hu0 : 0 < u) (_hu1 : u < 1) (_hv0 : 0 < v) (_hv1 : v < 1)
    (hx1_d5 : x1 ≤ (1 - u) * (1 - v)) :
    let T := RealSqrtField.sqrt (u * (1 - u) * v * (1 - v))
    let lam := 1 + T
    0 ≤ lam * lam * lam * lam * lam - (u + v + x1) * (lam * lam * lam) + u * v * lam := by
  intro T lam
  have hT_nn : 0 ≤ T := RealSqrtField.sqrt_nonneg _
  have hlam1 : 1 ≤ lam := by grind
  have hlam_nn : 0 ≤ lam := by
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
  have huv_le1 : u * v ≤ 1 := by
    have := mul_le_mul_of_nonneg (show u ≤ 1 by grind) (show v ≤ 1 by grind)
      (show 0 ≤ u by grind) (show (0 : K) ≤ 1 by have := OrderedRing.zero_lt_one (R := K); grind)
    grind
  have hsum : u + v + x1 ≤ 1 + u * v := by grind
  have h1 : 0 ≤ (lam * lam - 1) * (lam * lam - u * v) := by
    have hl2 : 1 ≤ lam * lam := by
      have := mul_le_mul_of_nonneg hlam1 hlam1 (show (0 : K) ≤ 1 by have := OrderedRing.zero_lt_one (R := K); grind) hlam_nn
      grind
    exact mul_nonneg (by grind) (by grind)
  have h2 : 0 ≤ (1 + u * v - (u + v + x1)) * (lam * lam) :=
    mul_nonneg (by grind) (sq_nonneg lam)
  have hfac : lam * lam * lam * lam * lam - (u + v + x1) * (lam * lam * lam) + u * v * lam =
      lam * ((lam * lam - 1) * (lam * lam - u * v) + (1 + u * v - (u + v + x1)) * (lam * lam)) := by
    grind
  rw [hfac]
  exact mul_nonneg hlam_nn (by grind)

/-- Vertex 1 `(x₃, x₄) = (1 - u, 0)` nonnegativity (both Case A1 and Case A2). -/
theorem vertex1_nonneg {u v x1 : K}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hx1_nn : 0 ≤ x1) (hx1_v : x1 ≤ v) (hx1_d5 : x1 ≤ (1 - u) * (1 - v)) :
    let T := RealSqrtField.sqrt (u * (1 - u) * v * (1 - v))
    let lam := 1 + T
    0 ≤ lam * ((lam * lam - 1) * (lam * lam - v) - x1 * (lam * lam - 1 + u)) -
        u * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) := by
  intro T lam
  let x1s : K := (1 - u) * (1 - v)
  have hx1s_pos : 0 < x1s := mul_pos (by grind) (by grind)
  have hT_sq : T * T = u * v * x1s := by
    have hprod : 0 ≤ u * (1 - u) * v * (1 - v) := by
      have h1 : 0 ≤ u * (1 - u) := mul_nonneg (by grind) (by grind)
      have h2 : 0 ≤ v * (1 - v) := mul_nonneg (by grind) (by grind)
      have := mul_nonneg h1 h2; grind
    have := RealSqrtField.sq_sqrt hprod
    grind
  have hT_nn : 0 ≤ T := RealSqrtField.sqrt_nonneg _
  have hlam_pos : 0 < lam := by
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
  have h2T_pos : 0 < 2 + T := by
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
  have hexp : lam * ((lam * lam - 1) * (lam * lam - v) - x1 * (lam * lam - 1 + u)) =
      lam * (T * (2 + T) * (1 - v - x1) + T * T * (2 + T) * (2 + T) - x1 * u) := by
    grind
  rw [hexp]
  rcases Std.IsLinearOrder.le_total x1s v with hA1 | hA2
  · -- **Case A1**: `x1* = (1 - u)(1 - v) ≤ v`.
    have h1mvx1 : u * (1 - v) ≤ 1 - v - x1 := by grind
    have hsqrt_le : RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) ≤ x1s := by
      have hprod_le : x1 * (1 - u) * (1 - v) ≤ x1s * x1s := by
        have := mul_le_mul_of_nonneg_right hx1_d5 (show 0 ≤ x1s by grind)
        grind
      have hnn : 0 ≤ x1 * (1 - u) * (1 - v) := by
        have := mul_nonneg hx1_nn (show 0 ≤ x1s by grind); grind
      have hle := sqrt_le_sqrt hnn hprod_le
      rw [sqrt_sq (show 0 ≤ x1s by grind)] at hle
      exact hle
    have h_step1 : (2 + T) * (T * (u * (1 - v) + 2 * T) - u * x1s) ≤
        lam * (T * (2 + T) * (1 - v - x1) + T * T * (2 + T) * (2 + T) - x1 * u) -
        u * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) := by
      have h_a : T * (2 + T) * (u * (1 - v)) ≤ T * (2 + T) * (1 - v - x1) :=
        mul_le_mul_of_nonneg_left h1mvx1 (mul_nonneg hT_nn (by grind))
      have h_b : x1 * u ≤ x1s * u := mul_le_mul_of_nonneg_right hx1_d5 (by grind)
      have h_c : u * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) ≤ u * x1s :=
        mul_le_mul_of_nonneg_left hsqrt_le (by grind)
      have h_d : lam * (T * (2 + T) * (u * (1 - v)) + T * T * (2 + T) * (2 + T) - x1s * u) ≤
          lam * (T * (2 + T) * (1 - v - x1) + T * T * (2 + T) * (2 + T) - x1 * u) :=
        mul_le_mul_of_nonneg_left (by grind) (by grind)
      have h_extra1 : 0 ≤ T * T * (2 + T) * (u * (1 - v)) :=
        mul_nonneg (mul_nonneg (sq_nonneg T) (by grind)) (mul_nonneg (by grind) (by grind))
      have h_extra2 : 0 ≤ T * T * (2 + T) * (T * (3 + T)) := by
        have h3T : 0 ≤ 3 + T := by have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
        exact mul_nonneg (mul_nonneg (sq_nonneg T) (by grind)) (mul_nonneg hT_nn h3T)
      have hid : lam * (T * (2 + T) * (u * (1 - v)) + T * T * (2 + T) * (2 + T) - x1s * u) - u * x1s =
          (2 + T) * (T * (u * (1 - v) + 2 * T) - u * x1s) +
          T * T * (2 + T) * (u * (1 - v)) + T * T * (2 + T) * (T * (3 + T)) := by
        grind
      grind
    -- Prove `T * (u*(1-v) + 2*T) - u*x1s ≥ 0`, i.e. `u*(1-v)*(T - (1-u)*(1-2*v)) ≥ 0`!
    have h_inner : 0 ≤ T * (u * (1 - v) + 2 * T) - u * x1s := by
      have hid2 : T * (u * (1 - v) + 2 * T) - u * x1s = u * (1 - v) * (T - (1 - u) * (1 - 2 * v)) := by
        grind
      rw [hid2]
      apply mul_nonneg (mul_nonneg (by grind) (by grind))
      rcases Std.IsLinearOrder.le_total (1 - 2 * v) 0 with hv_big | hv_small
      · have hprod : (1 - u) * (1 - 2 * v) ≤ 0 := by
          have := mul_nonneg (show 0 ≤ 1 - u by grind) (show 0 ≤ -(1 - 2 * v) by grind); grind
        grind
      · -- `1 - 2*v ≥ 0`: square both sides!
        have hsq_ge : ((1 - u) * (1 - 2 * v)) * ((1 - u) * (1 - 2 * v)) ≤ T * T := by
          have h1mv_pos : 0 < 1 - v := by grind
          have hu1mv : 1 - 2 * v ≤ u * (1 - v) := by grind
          have h1 : v * (1 - v) * (1 - 2 * v) ≤ v * (1 - v) * (u * (1 - v)) :=
            mul_le_mul_of_nonneg_left hu1mv (mul_nonneg (by grind) (by grind))
          have h2 : x1s * ((1 - 2 * v) * (1 - 2 * v)) ≤ v * ((1 - 2 * v) * (1 - 2 * v)) :=
            mul_le_mul_of_nonneg_right hA1 (sq_nonneg _)
          have h3 : 0 ≤ v * v * (1 - 2 * v) := mul_nonneg (sq_nonneg v) hv_small
          have h4 : (1 - v) * ((1 - u) * (1 - 2 * v) * (1 - 2 * v)) ≤
              (1 - v) * (u * v * (1 - v)) := by grind
          have h5 : (1 - u) * (1 - 2 * v) * (1 - 2 * v) ≤ u * v * (1 - v) :=
            le_of_mul_le_mul_left h1mv_pos h4
          have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 - u by grind)
          grind
        have := le_of_sq_le_sq hT_nn hsq_ge
        grind
    have := mul_nonneg (show 0 ≤ 2 + T by grind) h_inner
    grind
  · -- **Case A2**: `v ≤ x1* = (1 - u)(1 - v)`.
    let su : K := RealSqrtField.sqrt u
    have hsu_nn : 0 ≤ su := RealSqrtField.sqrt_nonneg u
    have hsu_sq : su * su = u := RealSqrtField.sq_sqrt (by grind)
    have hsu_le1 : su ≤ 1 := by
      have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
      exact le_of_sq_le_sq (by grind) (by grind)
    have h1m2v : 0 ≤ 1 - 2 * v := by
      have : 0 ≤ u * (1 - v) := mul_nonneg (by grind) (by grind)
      grind
    -- Key inequality 1: `u * v ≤ su * T` (since `v ≤ x1*`!).
    have huv_le : u * v ≤ su * T := by
      apply le_of_sq_le_sq (mul_nonneg hsu_nn hT_nn)
      have h1 : u * v * v ≤ u * v * x1s := mul_le_mul_of_nonneg_left hA2 (mul_nonneg (by grind) (by grind))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u by grind)
      have hr : (su * T) * (su * T) = u * (u * v * x1s) := by grind
      grind
    -- Key inequality 2: `u * √(x1 * x1*) ≤ su * T` (since `x1 ≤ v`!).
    have hsqrt_le : u * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) ≤ su * T := by
      apply le_of_sq_le_sq (mul_nonneg hsu_nn hT_nn)
      have hnn : 0 ≤ x1 * (1 - u) * (1 - v) := by
        have := mul_nonneg hx1_nn (show 0 ≤ x1s by grind); grind
      have hsq : RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) *
          RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) = x1 * x1s := by
        have := RealSqrtField.sq_sqrt hnn; grind
      have h1 : x1 * x1s ≤ v * x1s := mul_le_mul_of_nonneg_right hx1_v (by grind)
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
      have hl : (u * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v))) *
          (u * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v))) = (u * u) * (x1 * x1s) := by grind
      have hr : (su * T) * (su * T) = (u * u) * (v * x1s) := by grind
      grind
    -- Key inequality 3: `su * v ≤ T` (since `v ≤ x1*`!).
    have hsuv_le_T : su * v ≤ T := by
      apply le_of_sq_le_sq hT_nn
      have h1 : u * v * v ≤ u * v * x1s := mul_le_mul_of_nonneg_left hA2 (mul_nonneg (by grind) (by grind))
      have hl : (su * v) * (su * v) = u * v * v := by grind
      grind
    -- One-line magic: `(1 - 2v) + 2T ≥ (1 - 2v) + 2 su v = su + (1 - su)(1 - 2v) ≥ su`!
    have hmagic : su ≤ 1 - 2 * v + 2 * T := by
      have hpos : 0 ≤ (1 - su) * (1 - 2 * v) := mul_nonneg (by grind) h1m2v
      grind
    -- Combine!
    have h_a : T * (2 + T) * (1 - 2 * v) ≤ T * (2 + T) * (1 - v - x1) :=
      mul_le_mul_of_nonneg_left (by grind) (mul_nonneg hT_nn (by grind))
    have h_b : x1 * u ≤ u * v := by
      have := mul_le_mul_of_nonneg_right hx1_v (show 0 ≤ u by grind); grind
    have h_c : lam * (T * (2 + T) * (1 - 2 * v) + T * T * (2 + T) * (2 + T) - u * v) ≤
        lam * (T * (2 + T) * (1 - v - x1) + T * T * (2 + T) * (2 + T) - x1 * u) :=
      mul_le_mul_of_nonneg_left (by grind) (by grind)
    have h_d : lam * (2 * T * (1 - 2 * v) + 4 * T * T - su * T) - su * T ≤
        lam * (T * (2 + T) * (1 - 2 * v) + T * T * (2 + T) * (2 + T) - u * v) -
        u * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) := by
      have he1 : 0 ≤ T * T * (1 - 2 * v) := mul_nonneg (sq_nonneg T) h1m2v
      have he2 : 0 ≤ T * T * (T * (4 + T)) := by
        have h4T : 0 ≤ 4 + T := by have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
        exact mul_nonneg (sq_nonneg T) (mul_nonneg hT_nn h4T)
      have hstep : 2 * T * (1 - 2 * v) + 4 * T * T - su * T ≤
          T * (2 + T) * (1 - 2 * v) + T * T * (2 + T) * (2 + T) - u * v := by grind
      have hstep2 := mul_le_mul_of_nonneg_left hstep (show 0 ≤ lam by grind)
      grind
    have h_final : 0 ≤ lam * (2 * T * (1 - 2 * v) + 4 * T * T - su * T) - su * T := by
      have hfac : lam * (2 * T * (1 - 2 * v) + 4 * T * T - su * T) - su * T =
          T * (lam * (2 * (1 - 2 * v + 2 * T - su)) + T * su) := by grind
      rw [hfac]
      have h1 : 0 ≤ lam * (2 * (1 - 2 * v + 2 * T - su)) :=
        mul_nonneg (by grind) (by grind)
      have h2 : 0 ≤ T * su := mul_nonneg hT_nn hsu_nn
      exact mul_nonneg hT_nn (by grind)
    grind

/-- Pure 2-variable Case B lemma: for `s > 0`, `q > 0`, `s + q ≤ 1`, `q (2 - s²) ≤ s`,
    `(s²(1-s²) - q²(2-s²))(1 + sq)((1-s²)s(2+sq) + q) ≥ (1-s²+q²) s³ q (2+sq)² (s - q(2-s²))`. -/
theorem caseB_two_var {s q : K}
    (hs0 : 0 < s) (hq0 : 0 < q) (hsq1 : s + q ≤ 1) (hb : q * (2 - s * s) ≤ s) :
    (1 - s * s + q * q) * (s * s * s) * q * ((2 + s * q) * (2 + s * q)) * (s - q * (2 - s * s)) ≤
    (s * s * (1 - s * s) - q * q * (2 - s * s)) * (1 + s * q) * ((1 - s * s) * s * (2 + s * q) + q) := by
  have hs1 : s < 1 := by grind
  have h1ms : 0 < 1 - s := by grind
  have h1ms2 : 0 < 1 - s * s := by
    have : 1 - s * s = (1 - s) * (1 + s) := by grind
    rw [this]; exact mul_pos h1ms (by grind)
  have h2ms2 : 0 < 2 - s * s := by grind
  have hT_nn : 0 ≤ s * q := mul_nonneg (by grind) (by grind)
  have hT_le : s * q ≤ 1 / 4 := by
    have h1 : s * q ≤ s * (1 - s) := mul_le_mul_of_nonneg_left (by grind) (by grind)
    have h2 : 0 ≤ (2 * s - 1) * (2 * s - 1) := sq_nonneg _
    have h4 : (4 : K) ≠ 0 := by
      have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
    have h4inv : 1 / 4 = (4 : K)⁻¹ := by rw [Field.div_eq_mul_inv]; grind
    have h4mul : (4 : K) * (4 : K)⁻¹ = 1 := Field.mul_inv_cancel h4
    grind
  -- Step 1: `q ≤ s * (1 - s²)`!
  have hq_le : q ≤ s * (1 - s * s) := by
    rcases Std.IsLinearOrder.le_total (s * s + s) 1 with hlow | hhigh
    · have hprod : 1 ≤ (1 - s * s) * (2 - s * s) := by
        have hfac : (1 - s * s) * (2 - s * s) - 1 = (1 - s - s * s) * (1 + s - s * s) := by grind
        have h2 : 0 ≤ 1 + s - s * s := by grind
        have := mul_nonneg (show 0 ≤ 1 - s - s * s by grind) h2
        grind
      have h1 : q * (2 - s * s) ≤ s * ((1 - s * s) * (2 - s * s)) := by
        have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ s by grind); grind
      have h2 : (2 - s * s) * q ≤ (2 - s * s) * (s * (1 - s * s)) := by grind
      exact le_of_mul_le_mul_left h2ms2 h2
    · have h1 : 1 ≤ s * (1 + s) := by grind
      have h2 : 1 * (1 - s) ≤ (s * (1 + s)) * (1 - s) :=
        mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - s by grind)
      grind
  -- Step 2: `s²(1-s²) - q²(2-s²) ≥ s(1-s²)(s - q(2-s²)) ≥ 0`!
  have hA_ge : s * (1 - s * s) * (s - q * (2 - s * s)) ≤ s * s * (1 - s * s) - q * q * (2 - s * s) := by
    have hrem : 0 ≤ q * (2 - s * s) * (s * (1 - s * s) - q) :=
      mul_nonneg (mul_nonneg (by grind) (by grind)) (by grind)
    grind
  -- Step 3: `1 - s² + q² ≤ 2 (1 - s)` (since `q ≤ 1 - s`)!
  have hD_le : 1 - s * s + q * q ≤ 2 * (1 - s) := by
    have hq2 : q * q ≤ (1 - s) * (1 - s) :=
      mul_le_mul_of_nonneg (by grind) (by grind) (by grind) (by grind)
    grind
  -- Step 4: `(2 + sq)² ≤ (9 / 2) * (1 + sq)`!
  have h2T_le : 2 * ((2 + s * q) * (2 + s * q)) ≤ 9 * (1 + s * q) := by
    have h4 : (4 : K) ≠ 0 := by
      have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
    have h4inv : 1 / 4 = (4 : K)⁻¹ := by rw [Field.div_eq_mul_inv]; grind
    have h4mul : (4 : K) * (4 : K)⁻¹ = 1 := Field.mul_inv_cancel h4
    have hsq_bound : 4 * (s * q) ≤ 1 := by grind
    have h1 : 0 ≤ s * q * (1 - 2 * (s * q)) := mul_nonneg hT_nn (by grind)
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
    grind
  -- Step 5: `2 * s * (1 + s) * (1 - s²) ≥ q * (9 * s² - 1 - s)`!
  have hcubic : q * (9 * s * s - 1 - s) ≤ 2 * s * (1 + s) * (1 - s * s) := by
    rcases Std.IsLinearOrder.le_total (9 * s * s - 1 - s) 0 with hneg | hpos
    · have hl : q * (9 * s * s - 1 - s) ≤ 0 := by
        have := mul_nonneg (show 0 ≤ q by grind) (show 0 ≤ -(9 * s * s - 1 - s) by grind); grind
      have hr : 0 ≤ 2 * s * (1 + s) * (1 - s * s) :=
        mul_nonneg (mul_nonneg (by grind) (by grind)) (by grind)
      grind
    · have h1 : q * (9 * s * s - 1 - s) ≤ (1 - s) * (9 * s * s - 1 - s) :=
        mul_le_mul_of_nonneg_right (by grind) hpos
      have hpoly : 0 ≤ 2 * s * (1 + s) * (1 + s) - (9 * s * s - 1 - s) := by
        have hid : 2 * s * (1 + s) * (1 + s) - (9 * s * s - 1 - s) =
            2 * s * ((1 - s) * (1 - s)) + s * (1 - s) + 1 := by grind
        rw [hid]
        have ha : 0 ≤ 2 * s * ((1 - s) * (1 - s)) := mul_nonneg (by grind) (sq_nonneg _)
        have hb' : 0 ≤ s * (1 - s) := mul_nonneg (by grind) (by grind)
        have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
        grind
      have h2 := mul_nonneg (show 0 ≤ 1 - s by grind) hpoly
      grind
  -- Step 6: Combine Steps 2, 3, 4, 5!
  -- From Step 5: `9 * s² * q ≤ (1 + s) * (2 * s * (1 - s²) + q)`.
  -- Multiply by `1 - s ≥ 0`: `9 * (1 - s) * s² * q ≤ (1 - s²) * (2 * s * (1 - s²) + q)`.
  have h56 : 9 * (1 - s) * (s * s) * q ≤ (1 - s * s) * (2 * s * (1 - s * s) + q) := by
    have h1 := mul_le_mul_of_nonneg_left (show 9 * s * s * q ≤ (1 + s) * (2 * s * (1 - s * s) + q) by grind)
      (show 0 ≤ 1 - s by grind)
    grind
  -- Use `2 * (1 - s) ≥ 1 - s² + q²`, so `9 * (1 - s² + q²) * s² * q ≤ 2 * (1 - s²) * (2*s*(1-s²) + q)`!
  have h57 : 9 * (1 - s * s + q * q) * (s * s) * q ≤ 2 * (1 - s * s) * (2 * s * (1 - s * s) + q) := by
    have h1 : (1 - s * s + q * q) * (9 * (s * s) * q) ≤ (2 * (1 - s)) * (9 * (s * s) * q) :=
      mul_le_mul_of_nonneg_right hD_le (mul_nonneg (mul_nonneg (by grind) (sq_nonneg s)) (by grind))
    grind
  -- Multiply by `1 + sq > 0` and use `2*(2+sq)² ≤ 9*(1+sq)`:
  have h58 : (1 - s * s + q * q) * (s * s) * q * ((2 + s * q) * (2 + s * q)) ≤
      (1 - s * s) * (1 + s * q) * ((1 - s * s) * s * (2 + s * q) + q) := by
    have h1 : 2 * ((1 - s * s + q * q) * (s * s) * q * ((2 + s * q) * (2 + s * q))) ≤
        9 * (1 - s * s + q * q) * (s * s) * q * (1 + s * q) := by
      have hq2_nn : 0 ≤ q * q := sq_nonneg q
      have hfac := mul_le_mul_of_nonneg_left h2T_le
        (mul_nonneg (mul_nonneg (show 0 ≤ 1 - s * s + q * q by grind) (sq_nonneg s)) (show 0 ≤ q by grind))
      grind
    have h2 : 9 * (1 - s * s + q * q) * (s * s) * q * (1 + s * q) ≤
        2 * (1 - s * s) * (2 * s * (1 - s * s) + q) * (1 + s * q) :=
      mul_le_mul_of_nonneg_right h57 (by grind)
    have h3 : 2 * s * (1 - s * s) + q ≤ (1 - s * s) * s * (2 + s * q) + q := by
      have : 0 ≤ (1 - s * s) * s * (s * q) := mul_nonneg (mul_nonneg (by grind) (by grind)) hT_nn
      grind
    have h4 : 2 * (1 - s * s) * (2 * s * (1 - s * s) + q) * (1 + s * q) ≤
        2 * ((1 - s * s) * (1 + s * q) * ((1 - s * s) * s * (2 + s * q) + q)) := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (show 0 ≤ 2 * (1 - s * s) by grind) (show 0 ≤ 1 + s * q by grind))
      grind
    have h02 : (0 : K) < 2 := by have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
    exact le_of_mul_le_mul_left h02 (by grind)
  -- Finally multiply by `s * (s - q*(2 - s²)) ≥ 0` and apply Step 2!
  have h59 := mul_le_mul_of_nonneg_right h58 (mul_nonneg (show 0 ≤ s by grind) (show 0 ≤ s - q * (2 - s * s) by grind))
  have h60 : s * (1 - s * s) * (s - q * (2 - s * s)) *
      ((1 + s * q) * ((1 - s * s) * s * (2 + s * q) + q)) ≤
      (s * s * (1 - s * s) - q * q * (2 - s * s)) *
      ((1 + s * q) * ((1 - s * s) * s * (2 + s * q) + q)) := by
    have hpos : 0 ≤ (1 + s * q) * ((1 - s * s) * s * (2 + s * q) + q) :=
      mul_nonneg (by grind) (by
        have : 0 ≤ (1 - s * s) * s * (2 + s * q) :=
          mul_nonneg (mul_nonneg (by grind) (by grind)) (by grind)
        grind)
    exact mul_le_mul_of_nonneg_right hA_ge hpos
  grind

/-- Vertex 3 `(x₃*, x₄*)` nonnegativity when `u ≤ v` (and by symmetry for all `u, v ∈ (0, 1)`). -/
theorem vertex3_nonneg_of_le {u v x1 : K}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (huv : u ≤ v) (hx1_nn : 0 ≤ x1) (hx1_u : x1 ≤ u) (hx1_d5 : x1 ≤ (1 - u) * (1 - v)) :
    let D := u + v - u * v
    let x3s := (1 - u) * v / D
    let x4s := (1 - v) * u / D
    let T := RealSqrtField.sqrt (u * (1 - u) * v * (1 - v))
    0 ≤ charPoly5 (1 + T) x1 u x3s x4s v := by
  intro D x3s x4s T
  let x1s : K := (1 - u) * (1 - v)
  let lam : K := 1 + T
  have hx1s_pos : 0 < x1s := mul_pos (by grind) (by grind)
  have hD_eq : D = 1 - x1s := by grind
  have hD_pos : 0 < D := by
    have h1 : x1s < 1 := by
      have := mul_le_mul_of_nonneg (show 1 - u ≤ 1 by grind) (show 1 - v ≤ 1 by grind)
        (show 0 ≤ 1 - u by grind) (show (0 : K) ≤ 1 by have := OrderedRing.zero_lt_one (R := K); grind)
      -- Strictly `< 1` since `1 - u < 1` and `1 - v < 1`:
      have h2 : (1 - u) * (1 - v) < 1 - u := by
        have := mul_pos (show 0 < 1 - u by grind) hv0; grind
      grind
    grind
  have hD_ne : D ≠ 0 := by grind
  have hD_mul : D * D⁻¹ = 1 := Field.mul_inv_cancel hD_ne
  have hT_nn : 0 ≤ T := RealSqrtField.sqrt_nonneg _
  have hT_sq : T * T = u * v * x1s := by
    have hprod : 0 ≤ u * (1 - u) * v * (1 - v) := by
      have := mul_nonneg (mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ 1 - u by grind))
                         (mul_nonneg (show 0 ≤ v by grind) (show 0 ≤ 1 - v by grind))
      grind
    have := RealSqrtField.sq_sqrt hprod; grind
  have hx3s_div : x3s = (1 - u) * v * D⁻¹ := Field.div_eq_mul_inv _ _
  have hx4s_div : x4s = (1 - v) * u * D⁻¹ := Field.div_eq_mul_inv _ _
  -- Compute `P(x1) = √(x1 * u * x3s * x4s * v) = √(x1 / x1s) * T² / D`!
  have hP_le : RealSqrtField.sqrt (x1 * u * x3s * x4s * v) ≤ T * T / D := by
    have hprod_eq : x1 * u * x3s * x4s * v = x1 * (u * (1 - u) * v * (1 - v)) * (u * v) * (D⁻¹ * D⁻¹) := by
      rw [hx3s_div, hx4s_div]; grind
    have hprod_nn : 0 ≤ x1 * u * x3s * x4s * v := by
      rw [hprod_eq]
      have h1 : 0 ≤ x1 * (u * (1 - u) * v * (1 - v)) := by
        have := mul_nonneg (mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ 1 - u by grind))
                           (mul_nonneg (show 0 ≤ v by grind) (show 0 ≤ 1 - v by grind))
        exact mul_nonneg hx1_nn (by grind)
      exact mul_nonneg (mul_nonneg h1 (mul_nonneg (by grind) (by grind))) (sq_nonneg _)
    apply le_of_sq_le_sq (div_nonneg_of_nonneg_pos (sq_nonneg T) hD_pos)
    rw [RealSqrtField.sq_sqrt hprod_nn, hprod_eq]
    have hr : (T * T / D) * (T * T / D) = x1s * (u * (1 - u) * v * (1 - v)) * (u * v) * (D⁻¹ * D⁻¹) := by
      rw [Field.div_eq_mul_inv]; grind
    rw [hr]
    have hfac_nn : 0 ≤ (u * (1 - u) * v * (1 - v)) * (u * v) * (D⁻¹ * D⁻¹) := by
      have h1 : 0 ≤ u * (1 - u) * v * (1 - v) := by
        have := mul_nonneg (mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ 1 - u by grind))
                           (mul_nonneg (show 0 ≤ v by grind) (show 0 ≤ 1 - v by grind))
        grind
      exact mul_nonneg (mul_nonneg h1 (mul_nonneg (by grind) (by grind))) (sq_nonneg _)
    have := mul_le_mul_of_nonneg_right hx1_d5 hfac_nn
    grind
  -- Exact decomposition of `D * charPoly5 (1+T) x1 u x3s x4s v`!
  -- `D * charPoly5 = T² (2+T)² (D(1+T) - (1-T)) + (x1* - x1)(1+T)(D T(2+T) + uv) + 2*(T² - D*P)`!
  have hdecomp : D * charPoly5 (1 + T) x1 u x3s x4s v =
      T * T * ((2 + T) * (2 + T)) * (D * (1 + T) - (1 - T)) +
      (x1s - x1) * (1 + T) * (D * T * (2 + T) + u * v) +
      2 * (T * T - D * RealSqrtField.sqrt (x1 * u * x3s * x4s * v)) := by
    unfold charPoly5
    rw [hx3s_div, hx4s_div]
    grind
  have hP_gap : 0 ≤ T * T - D * RealSqrtField.sqrt (x1 * u * x3s * x4s * v) := by
    have h1 := mul_le_mul_of_nonneg_left hP_le (show 0 ≤ D by grind)
    have h2 : D * (T * T / D) = T * T := by rw [Field.div_eq_mul_inv]; grind
    grind
  apply le_of_mul_le_mul_left hD_pos
  have hl0 : D * 0 = 0 := by grind
  rw [hl0, hdecomp]
  rcases Std.IsLinearOrder.le_total (1 - T) (D * (1 + T)) with hpos_case | hneg_case
  · -- Subcase B1: `D (1 + T) ≥ 1 - T` → sum of three nonnegative terms!
    have ht1 : 0 ≤ T * T * ((2 + T) * (2 + T)) * (D * (1 + T) - (1 - T)) :=
      mul_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg _)) (by grind)
    have ht2 : 0 ≤ (x1s - x1) * (1 + T) * (D * T * (2 + T) + u * v) := by
      have ha : 0 ≤ 1 + T := by have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
      have hb : 0 ≤ D * T * (2 + T) := mul_nonneg (mul_nonneg (by grind) hT_nn) (by grind)
      have hc : 0 ≤ u * v := mul_nonneg (by grind) (by grind)
      exact mul_nonneg (mul_nonneg (by grind) ha) (by grind)
    grind
  · -- Subcase B2: `D (1 + T) ≤ 1 - T` → apply `caseB_two_var` with `s = √x1s`, `q = √(uv)`!
    let s : K := RealSqrtField.sqrt x1s
    let q : K := RealSqrtField.sqrt (u * v)
    have hs_pos : 0 < s := sqrt_pos_of_pos hx1s_pos
    have hq_pos : 0 < q := sqrt_pos_of_pos (mul_pos hu0 hv0)
    have hs_sq : s * s = x1s := RealSqrtField.sq_sqrt (by grind)
    have hq_sq : q * q = u * v := RealSqrtField.sq_sqrt (mul_nonneg (by grind) (by grind))
    have hT_eq : T = s * q := by
      have huv_nn : 0 ≤ u * v := mul_nonneg (by grind) (by grind)
      have h1 := sqrt_mul huv_nn (show 0 ≤ x1s by grind)
      have h2 : u * (1 - u) * v * (1 - v) = (u * v) * x1s := by grind
      show RealSqrtField.sqrt (u * (1 - u) * v * (1 - v)) = s * q
      rw [h2, h1]; grind
    have hsq1 : s + q ≤ 1 := by
      have hs1 : s ≤ 1 := by
        have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
        exact le_of_sq_le_sq (by grind) (by grind)
      have hq_le_1ms : q ≤ 1 - s := by
        apply le_of_sq_le_sq (by grind)
        have ham := am_gm_two (show 0 ≤ 1 - u by grind) (show 0 ≤ 1 - v by grind)
        have h1 : (1 - s) * (1 - s) - q * q = (1 - u) + (1 - v) - 2 * s := by grind
        grind
      grind
    have hD_s : D = 1 - s * s := by grind
    have hb_sq : q * (2 - s * s) ≤ s := by
      have hnc : (1 - s * s) * (1 + s * q) ≤ 1 - s * q := by rw [← hD_s, ← hT_eq]; exact hneg_case
      have h1 : s * (q * (2 - s * s)) ≤ s * s := by grind
      exact le_of_mul_le_mul_left hs_pos h1
    -- Since `u ≤ v` and `u + v = 1 - s² + q²`, we have `2v ≥ 1 - s² + q²`, so `u*(1 - s² + q²) ≤ 2*q²`!
    have hden_pos : 0 < 1 - s * s + q * q := by
      have hq2 := sq_nonneg q; grind
    have hu_bound : u * (1 - s * s + q * q) ≤ 2 * (q * q) := by
      have huv_sum : u + v = 1 - s * s + q * q := by grind
      have h2v : 1 - s * s + q * q ≤ 2 * v := by grind
      have := mul_le_mul_of_nonneg_left h2v (show 0 ≤ u by grind)
      grind
    have hx1_gap : s * s * (1 - s * s) - q * q * (2 - s * s) ≤ (x1s - x1) * (1 - s * s + q * q) := by
      have h1 : x1 * (1 - s * s + q * q) ≤ u * (1 - s * s + q * q) :=
        mul_le_mul_of_nonneg_right hx1_u (by grind)
      have h2 : x1 * (1 - s * s + q * q) ≤ 2 * (q * q) := Std.IsPreorder.le_trans _ _ _ h1 hu_bound
      have h3 : (x1s - x1) * (1 - s * s + q * q) =
          s * s * (1 - s * s + q * q) - x1 * (1 - s * s + q * q) := by rw [← hs_sq]; grind
      have h4 : s * s * (1 - s * s) - q * q * (2 - s * s) =
          s * s * (1 - s * s + q * q) - 2 * (q * q) := by grind
      rw [h3, h4]; grind
    have h2v := caseB_two_var hs_pos hq_pos hsq1 hb_sq
    have h2v_q := mul_le_mul_of_nonneg_left h2v (show 0 ≤ q by grind)
    have hLHS_ge : q * ((s * s * (1 - s * s) - q * q * (2 - s * s)) * (1 + s * q) *
        ((1 - s * s) * s * (2 + s * q) + q)) ≤
        (1 - s * s + q * q) * ((x1s - x1) * (1 + T) * (D * T * (2 + T) + u * v)) := by
      have hfac_nn : 0 ≤ (1 + s * q) * (D * T * (2 + T) + u * v) := by
        have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
        have ha : 0 ≤ 1 + s * q := by have := mul_nonneg (show 0 ≤ s by grind) (show 0 ≤ q by grind); grind
        have hb : 0 ≤ D * T * (2 + T) := mul_nonneg (mul_nonneg (by grind) hT_nn) (by grind)
        have hc : 0 ≤ u * v := mul_nonneg (by grind) (by grind)
        exact mul_nonneg ha (by grind)
      have hstep := mul_le_mul_of_nonneg_right hx1_gap hfac_nn
      have hid1 : q * ((s * s * (1 - s * s) - q * q * (2 - s * s)) * (1 + s * q) *
          ((1 - s * s) * s * (2 + s * q) + q)) =
          (s * s * (1 - s * s) - q * q * (2 - s * s)) * ((1 + s * q) * (D * T * (2 + T) + u * v)) := by
        rw [hD_s, hT_eq, ← hq_sq]; grind
      have hid2 : (x1s - x1) * (1 - s * s + q * q) * ((1 + s * q) * (D * T * (2 + T) + u * v)) =
          (1 - s * s + q * q) * ((x1s - x1) * (1 + T) * (D * T * (2 + T) + u * v)) := by
        rw [hT_eq]; grind
      rw [hid1, ← hid2]; exact hstep
    have hRHS_eq : q * ((1 - s * s + q * q) * (s * s * s) * q * ((2 + s * q) * (2 + s * q)) *
        (s - q * (2 - s * s))) =
        (1 - s * s + q * q) * (T * T * ((2 + T) * (2 + T)) * ((1 - T) - D * (1 + T))) := by
      rw [hD_s, hT_eq]; grind
    have hprod_le : (1 - s * s + q * q) * (T * T * ((2 + T) * (2 + T)) * ((1 - T) - D * (1 + T))) ≤
        (1 - s * s + q * q) * ((x1s - x1) * (1 + T) * (D * T * (2 + T) + u * v)) := by
      rw [← hRHS_eq]
      exact Std.IsPreorder.le_trans _ _ _ h2v_q hLHS_ge
    have hcancel := le_of_mul_le_mul_left hden_pos hprod_le
    grind

/-- Vertex 3 `(x₃*, x₄*)` nonnegativity for ALL `u, v ∈ (0, 1)` (by `u ↔ v` symmetry). -/
theorem vertex3_nonneg {u v x1 : K}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hx1_nn : 0 ≤ x1) (hx1_u : x1 ≤ u) (hx1_v : x1 ≤ v) (hx1_d5 : x1 ≤ (1 - u) * (1 - v)) :
    let D := u + v - u * v
    let x3s := (1 - u) * v / D
    let x4s := (1 - v) * u / D
    let T := RealSqrtField.sqrt (u * (1 - u) * v * (1 - v))
    0 ≤ charPoly5 (1 + T) x1 u x3s x4s v := by
  rcases Std.IsLinearOrder.le_total u v with huv | hvu
  · exact vertex3_nonneg_of_le hu0 hu1 hv0 hv1 huv hx1_nn hx1_u hx1_d5
  · have hsym := vertex3_nonneg_of_le hv0 hv1 hu0 hu1 hvu hx1_nn hx1_v (by grind)
    -- `charPoly5` is invariant under `(x1, u, x3s, x4s, v) ↦ (x1, v, x4s, x3s, u)`!
    have hD_eq : v + u - v * u = u + v - u * v := by grind
    have hT_eq : RealSqrtField.sqrt (v * (1 - v) * u * (1 - u)) =
        RealSqrtField.sqrt (u * (1 - u) * v * (1 - v)) := by
      have : v * (1 - v) * u * (1 - u) = u * (1 - u) * v * (1 - v) := by grind
      rw [this]
    show 0 ≤ charPoly5 (1 + RealSqrtField.sqrt (u * (1 - u) * v * (1 - v))) x1 u
        ((1 - u) * v / (u + v - u * v)) ((1 - v) * u / (u + v - u * v)) v
    dsimp only [charPoly5] at hsym ⊢
    rw [hD_eq, hT_eq] at hsym
    have hP_eq2 : RealSqrtField.sqrt (x1 * v * ((1 - v) * u / (u + v - u * v)) * ((1 - u) * v / (u + v - u * v)) * u) =
        RealSqrtField.sqrt (x1 * u * ((1 - u) * v / (u + v - u * v)) * ((1 - v) * u / (u + v - u * v)) * v) := by
      have : x1 * v * ((1 - v) * u / (u + v - u * v)) * ((1 - u) * v / (u + v - u * v)) * u =
             x1 * u * ((1 - u) * v / (u + v - u * v)) * ((1 - v) * u / (u + v - u * v)) * v := by grind
      rw [this]
    rw [hP_eq2] at hsym
    grind

/-- Helper: a linear functional nonnegative at all 4 vertices of the quadrilateral
    `{(x3, x4) ≥ 0 : x3 + (1-u) x4 ≤ 1-u, (1-v) x3 + x4 ≤ 1-v}` is nonnegative on the whole polygon. -/
theorem quad_linear_nonneg {C A B u v x3 x4 x3s x4s : K}
    (h1mu : 0 < 1 - u) (h1mv : 0 < 1 - v)
    (hx3s : 0 < x3s) (hx4s : 0 < x4s)
    (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
    (hd2 : x3 + (1 - u) * x4 ≤ 1 - u) (hd3 : (1 - v) * x3 + x4 ≤ 1 - v)
    (hl2 : x3s + (1 - u) * x4s = 1 - u) (hl3 : (1 - v) * x3s + x4s = 1 - v)
    (hV0 : 0 ≤ C) (hV1 : 0 ≤ C - A * (1 - u)) (hV2 : 0 ≤ C - B * (1 - v))
    (hV3 : 0 ≤ C - A * x3s - B * x4s) :
    0 ≤ C - A * x3 - B * x4 := by
  rcases Std.IsLinearOrder.le_total (x4 * x3s) (x3 * x4s) with htri1 | htri2
  · let α3 : K := x4 / x4s
    let α1 : K := (x3 - α3 * x3s) / (1 - u)
    let α0 : K := 1 - α1 - α3
    have hα3_nn : 0 ≤ α3 := div_nonneg_of_nonneg_pos hx4 hx4s
    have hx4s_inv := Field.mul_inv_cancel (show x4s ≠ 0 by grind)
    have h1mu_inv := Field.mul_inv_cancel (show 1 - u ≠ 0 by grind)
    have hnum_nn : 0 ≤ x3 - α3 * x3s := by
      have h1 : α3 * x3s = (x4 * x3s) * x4s⁻¹ := by
        show (x4 / x4s) * x3s = _; rw [Field.div_eq_mul_inv]; grind
      have h2 : (x4 * x3s) * x4s⁻¹ ≤ (x3 * x4s) * x4s⁻¹ :=
        mul_le_mul_of_nonneg_right htri1 (inv_nonneg_of_pos hx4s)
      have h3 : (x3 * x4s) * x4s⁻¹ = x3 := by grind
      rw [← h1, h3] at h2; grind
    have hα1_nn : 0 ≤ α1 := div_nonneg_of_nonneg_pos hnum_nn h1mu
    have hx3_eq : α1 * (1 - u) + α3 * x3s = x3 := by
      show ((x3 - α3 * x3s) / (1 - u)) * (1 - u) + α3 * x3s = x3
      rw [Field.div_eq_mul_inv]; grind
    have hx4_eq : α3 * x4s = x4 := by
      show (x4 / x4s) * x4s = x4
      rw [Field.div_eq_mul_inv]; grind
    have hα0_nn : 0 ≤ α0 := by
      have hsum_eq : (1 - u) * (α1 + α3) = x3 + (1 - u) * x4 := by grind
      have hle : (1 - u) * (α1 + α3) ≤ (1 - u) * 1 := by grind
      have := le_of_mul_le_mul_left h1mu hle
      grind
    have hcomb : C - A * x3 - B * x4 =
        α0 * C + α1 * (C - A * (1 - u)) + α3 * (C - A * x3s - B * x4s) := by grind
    rw [hcomb]
    have t0 := mul_nonneg hα0_nn hV0
    have t1 := mul_nonneg hα1_nn hV1
    have t3 := mul_nonneg hα3_nn hV3
    grind
  · let α3 : K := x3 / x3s
    let α2 : K := (x4 - α3 * x4s) / (1 - v)
    let α0 : K := 1 - α2 - α3
    have hα3_nn : 0 ≤ α3 := div_nonneg_of_nonneg_pos hx3 hx3s
    have hx3s_inv := Field.mul_inv_cancel (show x3s ≠ 0 by grind)
    have h1mv_inv := Field.mul_inv_cancel (show 1 - v ≠ 0 by grind)
    have hnum_nn : 0 ≤ x4 - α3 * x4s := by
      have h1 : α3 * x4s = (x3 * x4s) * x3s⁻¹ := by
        show (x3 / x3s) * x4s = _; rw [Field.div_eq_mul_inv]; grind
      have h2 : (x3 * x4s) * x3s⁻¹ ≤ (x4 * x3s) * x3s⁻¹ :=
        mul_le_mul_of_nonneg_right htri2 (inv_nonneg_of_pos hx3s)
      have h3 : (x4 * x3s) * x3s⁻¹ = x4 := by grind
      rw [← h1, h3] at h2; grind
    have hα2_nn : 0 ≤ α2 := div_nonneg_of_nonneg_pos hnum_nn h1mv
    have hx4_eq : α2 * (1 - v) + α3 * x4s = x4 := by
      show ((x4 - α3 * x4s) / (1 - v)) * (1 - v) + α3 * x4s = x4
      rw [Field.div_eq_mul_inv]; grind
    have hx3_eq : α3 * x3s = x3 := by
      show (x3 / x3s) * x3s = x3
      rw [Field.div_eq_mul_inv]; grind
    have hα0_nn : 0 ≤ α0 := by
      have hsum_eq : (1 - v) * (α2 + α3) = (1 - v) * x3 + x4 := by grind
      have hle : (1 - v) * (α2 + α3) ≤ (1 - v) * 1 := by grind
      have := le_of_mul_le_mul_left h1mv hle
      grind
    have hcomb : C - A * x3 - B * x4 =
        α0 * C + α2 * (C - B * (1 - v)) + α3 * (C - A * x3s - B * x4s) := by grind
    rw [hcomb]
    have t0 := mul_nonneg hα0_nn hV0
    have t2 := mul_nonneg hα2_nn hV2
    have t3 := mul_nonneg hα3_nn hV3
    grind

/-- **Core 5-Cycle Polynomial Theorem**:
    For any `x₁, u, x₃, x₄, v ∈ [0, 1]` with `u, v ∈ (0, 1)`, `x₁ ≤ min(u, v)`, and the three
    `4 × 4` minor inequalities `d₅ = (1-u)(1-v) - x₁ ≥ 0`, `d₂ = (1-u)(1-x₄) - x₃ ≥ 0`,
    `d₃ = (1-v)(1-x₃) - x₄ ≥ 0`:
      `charPoly5 (1 + √(u(1-u)v(1-v))) x₁ u x₃ x₄ v ≥ 0`. -/
theorem five_cycle_char_poly_nonneg {x1 u x3 x4 v : K}
    (hx1_nn : 0 ≤ x1) (hx3_nn : 0 ≤ x3) (hx4_nn : 0 ≤ x4)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hx1_u : x1 ≤ u) (hx1_v : x1 ≤ v)
    (hd5 : x1 ≤ (1 - u) * (1 - v))
    (hd2 : x3 + (1 - u) * x4 ≤ 1 - u)
    (hd3 : (1 - v) * x3 + x4 ≤ 1 - v) :
    let T := RealSqrtField.sqrt (u * (1 - u) * v * (1 - v))
    0 ≤ charPoly5 (1 + T) x1 u x3 x4 v := by
  intro T
  let lam : K := 1 + T
  let D : K := u + v - u * v
  let x1s : K := (1 - u) * (1 - v)
  let x3s : K := (1 - u) * v / D
  let x4s : K := (1 - v) * u / D
  have h1mu_pos : 0 < 1 - u := by grind
  have h1mv_pos : 0 < 1 - v := by grind
  have hD_pos : 0 < D := by
    have : 0 < u * (1 - v) := mul_pos hu0 h1mv_pos
    grind
  have hD_ne : D ≠ 0 := by grind
  have hD_mul : D * D⁻¹ = 1 := Field.mul_inv_cancel hD_ne
  have hx3s_pos : 0 < x3s := div_pos_of_pos (mul_pos h1mu_pos hv0) hD_pos
  have hx4s_pos : 0 < x4s := div_pos_of_pos (mul_pos h1mv_pos hu0) hD_pos
  -- Linearize `-2 √(x₁ u x₃ x₄ v)` via AM-GM with weights `w, w'` tight at `(x₃*, x₄*)`!
  let w : K := u * RealSqrtField.sqrt (x1 * (1 - v) / (1 - u))
  let wp : K := v * RealSqrtField.sqrt (x1 * (1 - u) / (1 - v))
  have hw_nn : 0 ≤ w := mul_nonneg (by grind) (RealSqrtField.sqrt_nonneg _)
  have hwp_nn : 0 ≤ wp := mul_nonneg (by grind) (RealSqrtField.sqrt_nonneg _)
  have hwwp : w * wp = u * v * x1 := by
    have ha : 0 ≤ x1 * (1 - v) / (1 - u) :=
      div_nonneg_of_nonneg_pos (mul_nonneg hx1_nn (by grind)) h1mu_pos
    have hb : 0 ≤ x1 * (1 - u) / (1 - v) :=
      div_nonneg_of_nonneg_pos (mul_nonneg hx1_nn (by grind)) h1mv_pos
    have hmul := sqrt_mul ha hb
    have hprod : (x1 * (1 - v) / (1 - u)) * (x1 * (1 - u) / (1 - v)) = x1 * x1 := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have h1 := Field.mul_inv_cancel (show 1 - u ≠ 0 by grind)
      have h2 := Field.mul_inv_cancel (show 1 - v ≠ 0 by grind)
      grind
    have hsq : RealSqrtField.sqrt (x1 * (1 - v) / (1 - u)) *
        RealSqrtField.sqrt (x1 * (1 - u) / (1 - v)) = x1 := by
      rw [← hmul, hprod, sqrt_sq hx1_nn]
    grind
  -- AM-GM: `2 √(x₁ u x₃ x₄ v) ≤ w x₃ + w' x₄`!
  have hamgm : 2 * RealSqrtField.sqrt (x1 * u * x3 * x4 * v) ≤ w * x3 + wp * x4 := by
    have h1 := am_gm_two (mul_nonneg hw_nn hx3_nn) (mul_nonneg hwp_nn hx4_nn)
    have h2 : (w * x3) * (wp * x4) = x1 * u * x3 * x4 * v := by grind
    rw [h2] at h1; exact h1
  -- Linearized lower bound `L(y3, y4) = C - A y3 - B y4`:
  let C : K := lam * lam * lam * lam * lam - (u + v + x1) * (lam * lam * lam) + u * v * lam
  let A : K := lam * (lam * lam - v - x1) + w
  let B : K := lam * (lam * lam - u - x1) + wp
  have hchar_ge_lin : C - A * x3 - B * x4 ≤ charPoly5 lam x1 u x3 x4 v := by
    unfold charPoly5; grind
  -- Evaluate `L` at all four vertices and verify `L ≥ 0`!
  have hV0 : 0 ≤ C := vertex0_nonneg hu0 hu1 hv0 hv1 hd5
  have hV1 : 0 ≤ C - A * (1 - u) := by
    have hw_1mu : w * (1 - u) = u * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) := by
      have ha : 0 ≤ x1 * (1 - v) / (1 - u) :=
        div_nonneg_of_nonneg_pos (mul_nonneg hx1_nn (by grind)) h1mu_pos
      have h1 := sqrt_mul ha (sq_nonneg (1 - u))
      rw [sqrt_sq (show 0 ≤ 1 - u by grind)] at h1
      have hprod : (x1 * (1 - v) / (1 - u)) * ((1 - u) * (1 - u)) = x1 * (1 - u) * (1 - v) := by
        rw [Field.div_eq_mul_inv]
        have := Field.mul_inv_cancel (show 1 - u ≠ 0 by grind)
        grind
      rw [hprod] at h1
      grind
    have h1 := vertex1_nonneg hu0 hu1 hv0 hv1 hx1_nn hx1_v hd5
    have hid : C - A * (1 - u) =
        lam * ((lam * lam - 1) * (lam * lam - v) - x1 * (lam * lam - 1 + u)) - w * (1 - u) := by
      grind
    rw [hid, hw_1mu]; exact h1
  have hV2 : 0 ≤ C - B * (1 - v) := by
    have hwp_1mv : wp * (1 - v) = v * RealSqrtField.sqrt (x1 * (1 - v) * (1 - u)) := by
      have hb : 0 ≤ x1 * (1 - u) / (1 - v) :=
        div_nonneg_of_nonneg_pos (mul_nonneg hx1_nn (by grind)) h1mv_pos
      have h1 := sqrt_mul hb (sq_nonneg (1 - v))
      rw [sqrt_sq (show 0 ≤ 1 - v by grind)] at h1
      have hprod : (x1 * (1 - u) / (1 - v)) * ((1 - v) * (1 - v)) = x1 * (1 - v) * (1 - u) := by
        rw [Field.div_eq_mul_inv]
        have := Field.mul_inv_cancel (show 1 - v ≠ 0 by grind)
        grind
      rw [hprod] at h1
      grind
    have h1 := vertex1_nonneg hv0 hv1 hu0 hu1 hx1_nn hx1_u (by grind)
    have hT_sym : RealSqrtField.sqrt (v * (1 - v) * u * (1 - u)) = T := by
      have : v * (1 - v) * u * (1 - u) = u * (1 - u) * v * (1 - v) := by grind
      rw [this]
    have hid : C - B * (1 - v) =
        lam * ((lam * lam - 1) * (lam * lam - u) - x1 * (lam * lam - 1 + v)) - wp * (1 - v) := by
      grind
    rw [hid, hwp_1mv]
    rw [hT_sym] at h1
    exact h1
  have hV3 : 0 ≤ C - A * x3s - B * x4s := by
    -- At `(x3s, x4s)`, AM-GM is exact: `w * x3s = wp * x4s = √(x1 * u * x3s * x4s * v)`!
    have hwx3 : w * x3s = u * v * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) / D := by
      have ha : 0 ≤ x1 * (1 - v) / (1 - u) :=
        div_nonneg_of_nonneg_pos (mul_nonneg hx1_nn (by grind)) h1mu_pos
      have h1 := sqrt_mul ha (sq_nonneg (1 - u))
      rw [sqrt_sq (show 0 ≤ 1 - u by grind)] at h1
      have hprod : (x1 * (1 - v) / (1 - u)) * ((1 - u) * (1 - u)) = x1 * (1 - u) * (1 - v) := by
        rw [Field.div_eq_mul_inv]
        have := Field.mul_inv_cancel (show 1 - u ≠ 0 by grind)
        grind
      rw [hprod] at h1
      show u * RealSqrtField.sqrt (x1 * (1 - v) / (1 - u)) * ((1 - u) * v / D) = _
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      grind
    have hwpx4 : wp * x4s = u * v * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) / D := by
      have hb : 0 ≤ x1 * (1 - u) / (1 - v) :=
        div_nonneg_of_nonneg_pos (mul_nonneg hx1_nn (by grind)) h1mv_pos
      have h1 := sqrt_mul hb (sq_nonneg (1 - v))
      rw [sqrt_sq (show 0 ≤ 1 - v by grind)] at h1
      have hprod : (x1 * (1 - u) / (1 - v)) * ((1 - v) * (1 - v)) = x1 * (1 - u) * (1 - v) := by
        rw [Field.div_eq_mul_inv]
        have := Field.mul_inv_cancel (show 1 - v ≠ 0 by grind)
        grind
      rw [hprod] at h1
      show v * RealSqrtField.sqrt (x1 * (1 - u) / (1 - v)) * ((1 - v) * u / D) = _
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      grind
    have hP_exact : RealSqrtField.sqrt (x1 * u * x3s * x4s * v) =
        u * v * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) / D := by
      have hnn_rhs : 0 ≤ u * v * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) / D :=
        div_nonneg_of_nonneg_pos (mul_nonneg (mul_nonneg (by grind) (by grind)) (RealSqrtField.sqrt_nonneg _)) hD_pos
      have hnn_lhs : 0 ≤ x1 * u * x3s * x4s * v := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx1_nn (by grind)) (by grind)) (by grind)) (by grind)
      have hsq_in : RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) *
          RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) = x1 * (1 - u) * (1 - v) :=
        RealSqrtField.sq_sqrt (mul_nonneg (mul_nonneg hx1_nn (by grind)) (by grind))
      have hsq_eq : RealSqrtField.sqrt (x1 * u * x3s * x4s * v) *
          RealSqrtField.sqrt (x1 * u * x3s * x4s * v) =
          (u * v * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) / D) *
          (u * v * RealSqrtField.sqrt (x1 * (1 - u) * (1 - v)) / D) := by
        rw [RealSqrtField.sq_sqrt hnn_lhs]
        show x1 * u * ((1 - u) * v / D) * ((1 - v) * u / D) * v = _
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
        grind
      exact le_antisymm
        (le_of_sq_le_sq hnn_rhs (by grind))
        (le_of_sq_le_sq (RealSqrtField.sqrt_nonneg _) (by grind))
    have h_eq : C - A * x3s - B * x4s = charPoly5 lam x1 u x3s x4s v := by
      unfold charPoly5; rw [hP_exact]; grind
    rw [h_eq]
    exact vertex3_nonneg hu0 hu1 hv0 hv1 hx1_nn hx1_u hx1_v hd5
  have hl2 : x3s + (1 - u) * x4s = 1 - u := by
    show (1 - u) * v / D + (1 - u) * ((1 - v) * u / D) = 1 - u
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hl3 : (1 - v) * x3s + x4s = 1 - v := by
    show (1 - v) * ((1 - u) * v / D) + (1 - v) * u / D = 1 - v
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hlin_nn : 0 ≤ C - A * x3 - B * x4 :=
    quad_linear_nonneg h1mu_pos h1mv_pos hx3s_pos hx4s_pos hx3_nn hx4_nn hd2 hd3 hl2 hl3 hV0 hV1 hV2 hV3
  exact Std.IsPreorder.le_trans _ _ _ hlin_nn hchar_ge_lin

end FiveCyclePoly

/-! ## Section 4: 5×5 Cyclic Cholesky Sum-of-Squares & Degenerate Cases -/

section CyclicCholesky

variable {K : Type} [RealSqrtField K]

/-- Exact 4-step Cholesky (LDLT) algebraic identity for the `5 × 5` cyclic form `rᵀ (λ I - H₀) r`. -/
theorem cholesky5_identity {lam a1 a2 a3 a4 a5 r1 r2 r3 r4 r5 : K}
    (hD1 : lam ≠ 0)
    (hD2 : lam * lam - a1 * a1 ≠ 0)
    (hD3 : lam * (lam * lam - a1 * a1 - a2 * a2) ≠ 0)
    (hD4 : lam * lam * lam * lam - (a1 * a1 + a2 * a2 + a3 * a3) * (lam * lam) + (a1 * a1) * (a3 * a3) ≠ 0) :
    let x1 := a1 * a1; let x2 := a2 * a2; let x3 := a3 * a3; let x4 := a4 * a4; let x5 := a5 * a5
    let S1 := x1 + x2 + x3 + x4 + x5
    let S2 := x1 * x3 + x2 * x4 + x3 * x5 + x4 * x1 + x5 * x2
    let D1 := lam
    let D2 := lam * lam - x1
    let D3 := lam * (lam * lam - x1 - x2)
    let D4 := lam * lam * lam * lam - (x1 + x2 + x3) * (lam * lam) + x1 * x3
    let D5 := lam * lam * lam * lam * lam - S1 * (lam * lam * lam) + S2 * lam - 2 * (a1 * a2 * a3 * a4 * a5)
    let L1 := D1 * r1 - a1 * r2 - a5 * r5
    let L2 := D2 * r2 - a2 * D1 * r3 - a1 * a5 * r5
    let L3 := D3 * r3 - a3 * D2 * r4 - a1 * a2 * a5 * r5
    let L4 := D4 * r4 - (a4 * D3 + a1 * a2 * a3 * a5) * r5
    lam * (r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 + r5 * r5) -
      2 * (a1 * r1 * r2 + a2 * r2 * r3 + a3 * r3 * r4 + a4 * r4 * r5 + a5 * r5 * r1) =
    L1 * L1 * D1⁻¹ + L2 * L2 * (D1 * D2)⁻¹ + L3 * L3 * (D2 * D3)⁻¹ +
      L4 * L4 * (D3 * D4)⁻¹ + (D5 * D4⁻¹) * (r5 * r5) := by
  intro x1 x2 x3 x4 x5 S1 S2 D1 D2 D3 D4 D5 L1 L2 L3 L4
  have i1 : D1 * D1⁻¹ = 1 := Field.mul_inv_cancel hD1
  have i2 : D2 * D2⁻¹ = 1 := Field.mul_inv_cancel hD2
  have i3 : D3 * D3⁻¹ = 1 := Field.mul_inv_cancel hD3
  have i4 : D4 * D4⁻¹ = 1 := Field.mul_inv_cancel hD4
  have i12 : (D1 * D2) * (D1 * D2)⁻¹ = 1 := Field.mul_inv_cancel (by
    intro h; have : D1⁻¹ * (D1 * D2) = D1⁻¹ * 0 := by rw [h]
    grind)
  have i23 : (D2 * D3) * (D2 * D3)⁻¹ = 1 := Field.mul_inv_cancel (by
    intro h; have : D2⁻¹ * (D2 * D3) = D2⁻¹ * 0 := by rw [h]
    grind)
  have i34 : (D3 * D4) * (D3 * D4)⁻¹ = 1 := Field.mul_inv_cancel (by
    intro h; have : D3⁻¹ * (D3 * D4) = D3⁻¹ * 0 := by rw [h]
    grind)
  -- Clear denominators by multiplying by `D1 * D2 * D3 * D4` (or let `grind` simplify inverses directly)!
  have inv12 : (D1 * D2)⁻¹ = D1⁻¹ * D2⁻¹ := by
    have : (D1 * D2) * ((D1 * D2)⁻¹ - D1⁻¹ * D2⁻¹) = 0 := by grind
    have hmul := congrArg (fun z => (D1 * D2)⁻¹ * z) this
    grind
  have inv23 : (D2 * D3)⁻¹ = D2⁻¹ * D3⁻¹ := by
    have : (D2 * D3) * ((D2 * D3)⁻¹ - D2⁻¹ * D3⁻¹) = 0 := by grind
    have hmul := congrArg (fun z => (D2 * D3)⁻¹ * z) this
    grind
  have inv34 : (D3 * D4)⁻¹ = D3⁻¹ * D4⁻¹ := by
    have : (D3 * D4) * ((D3 * D4)⁻¹ - D3⁻¹ * D4⁻¹) = 0 := by grind
    have hmul := congrArg (fun z => (D3 * D4)⁻¹ * z) this
    grind
  rw [inv12, inv23, inv34]
  -- Verify step-by-step elimination so ring degree stays tiny!
  have step1 : lam * (r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 + r5 * r5) -
      2 * (a1 * r1 * r2 + a2 * r2 * r3 + a3 * r3 * r4 + a4 * r4 * r5 + a5 * r5 * r1) -
      L1 * L1 * D1⁻¹ =
      (D2 * D1⁻¹) * (r2 * r2) - 2 * a2 * r2 * r3 - 2 * (a1 * a5 * D1⁻¹) * r2 * r5 +
      lam * (r3 * r3 + r4 * r4) - 2 * (a3 * r3 * r4 + a4 * r4 * r5) +
      ((lam * lam - x5) * D1⁻¹) * (r5 * r5) := by grind
  have step2 : (D2 * D1⁻¹) * (r2 * r2) - 2 * a2 * r2 * r3 - 2 * (a1 * a5 * D1⁻¹) * r2 * r5 +
      lam * (r3 * r3 + r4 * r4) - 2 * (a3 * r3 * r4 + a4 * r4 * r5) +
      ((lam * lam - x5) * D1⁻¹) * (r5 * r5) -
      L2 * L2 * (D1⁻¹ * D2⁻¹) =
      (D3 * D2⁻¹) * (r3 * r3) - 2 * a3 * r3 * r4 - 2 * (a1 * a2 * a5 * D2⁻¹) * r3 * r5 +
      lam * (r4 * r4) - 2 * a4 * r4 * r5 +
      ((lam * (lam * lam - x1 - x5)) * D2⁻¹) * (r5 * r5) := by grind
  have step3 : (D3 * D2⁻¹) * (r3 * r3) - 2 * a3 * r3 * r4 - 2 * (a1 * a2 * a5 * D2⁻¹) * r3 * r5 +
      lam * (r4 * r4) - 2 * a4 * r4 * r5 +
      ((lam * (lam * lam - x1 - x5)) * D2⁻¹) * (r5 * r5) -
      L3 * L3 * (D2⁻¹ * D3⁻¹) =
      (D4 * D3⁻¹) * (r4 * r4) - 2 * ((a4 * D3 + a1 * a2 * a3 * a5) * D3⁻¹) * r4 * r5 +
      ((lam * lam * (lam * lam - x1 - x2 - x5) + x2 * x5) * D3⁻¹) * (r5 * r5) := by grind
  have step4 : (D4 * D3⁻¹) * (r4 * r4) - 2 * ((a4 * D3 + a1 * a2 * a3 * a5) * D3⁻¹) * r4 * r5 +
      ((lam * lam * (lam * lam - x1 - x2 - x5) + x2 * x5) * D3⁻¹) * (r5 * r5) -
      L4 * L4 * (D3⁻¹ * D4⁻¹) =
      (D5 * D4⁻¹) * (r5 * r5) := by
    have hcoeff : D4 * (lam * lam * (lam * lam - x1 - x2 - x5) + x2 * x5) -
        (a4 * D3 + a1 * a2 * a3 * a5) * (a4 * D3 + a1 * a2 * a3 * a5) = D3 * D5 := by grind
    grind
  grind

/-- Nondegenerate (`λ > 1`) `5 × 5` cyclic quadratic form bound from `d₁ ≥ 0` and `charPoly5 ≥ 0`. -/
theorem five_cycle_quad_nonneg_of_gt_one {lam a1 a2 a3 a4 a5 r1 r2 r3 r4 r5 : K}
    (hlam : 1 < lam)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5)
    (hx1 : a1 * a1 ≤ 1) (hx3 : a3 * a3 ≤ 1)
    (hd1 : 0 ≤ (1 - a1 * a1) * (1 - a3 * a3) - a2 * a2)
    (hchar : 0 ≤ charPoly5 lam (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5)) :
    2 * (a1 * r1 * r2 + a2 * r2 * r3 + a3 * r3 * r4 + a4 * r4 * r5 + a5 * r5 * r1) ≤
    lam * (r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 + r5 * r5) := by
  let x1 := a1 * a1; let x2 := a2 * a2; let x3 := a3 * a3; let x4 := a4 * a4; let x5 := a5 * a5
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hD1_pos : 0 < lam := by grind
  have hlam2_gt1 : 1 < lam * lam := by
    have h1 : 1 * lam < lam * lam := by
      have := mul_pos (show 0 < lam - 1 by grind) hD1_pos; grind
    grind
  have hD2_pos : 0 < lam * lam - x1 := by grind
  have hx12_le1 : x1 + x2 ≤ 1 := by
    have hprod : 0 ≤ x3 * (1 - x1) := mul_nonneg (sq_nonneg a3) (by grind)
    grind
  have hD3_pos : 0 < lam * (lam * lam - x1 - x2) := mul_pos hD1_pos (by grind)
  have hD4_pos : 0 < lam * lam * lam * lam - (x1 + x2 + x3) * (lam * lam) + x1 * x3 := by
    have hid : lam * lam * lam * lam - (x1 + x2 + x3) * (lam * lam) + x1 * x3 =
        (lam * lam - 1) * (lam * lam + 1 - x1 - x2 - x3) + ((1 - x1) * (1 - x3) - x2) := by
      grind
    have hx1x3_le1 : x1 * x3 ≤ 1 := by
      have := mul_le_mul_of_nonneg hx1 hx3 (sq_nonneg a1) (by grind); grind
    have hbr : 0 < lam * lam + 1 - x1 - x2 - x3 := by grind
    have hprod := mul_pos (show 0 < lam * lam - 1 by grind) hbr
    grind
  have hP_eq : RealSqrtField.sqrt (x1 * x2 * x3 * x4 * x5) = a1 * a2 * a3 * a4 * a5 := by
    have ha_nn : 0 ≤ a1 * a2 * a3 * a4 * a5 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha1 ha2) ha3) ha4) ha5
    have hprod : x1 * x2 * x3 * x4 * x5 = (a1 * a2 * a3 * a4 * a5) * (a1 * a2 * a3 * a4 * a5) := by
      grind
    rw [hprod, sqrt_sq ha_nn]
  have hD5_nn : 0 ≤ lam * lam * lam * lam * lam - (x1 + x2 + x3 + x4 + x5) * (lam * lam * lam) +
      (x1 * x3 + x2 * x4 + x3 * x5 + x4 * x1 + x5 * x2) * lam - 2 * (a1 * a2 * a3 * a4 * a5) := by
    unfold charPoly5 at hchar
    rw [hP_eq] at hchar
    exact hchar
  have hchol := cholesky5_identity (a4 := a4) (a5 := a5)
    (r1 := r1) (r2 := r2) (r3 := r3) (r4 := r4) (r5 := r5)
    (show lam ≠ 0 by grind) (show lam * lam - x1 ≠ 0 by grind)
    (show lam * (lam * lam - x1 - x2) ≠ 0 by grind)
    (show lam * lam * lam * lam - (x1 + x2 + x3) * (lam * lam) + x1 * x3 ≠ 0 by grind)
  let D1 := lam
  let D2 := lam * lam - x1
  let D3 := lam * (lam * lam - x1 - x2)
  let D4 := lam * lam * lam * lam - (x1 + x2 + x3) * (lam * lam) + x1 * x3
  let D5 := lam * lam * lam * lam * lam - (x1 + x2 + x3 + x4 + x5) * (lam * lam * lam) +
      (x1 * x3 + x2 * x4 + x3 * x5 + x4 * x1 + x5 * x2) * lam - 2 * (a1 * a2 * a3 * a4 * a5)
  let L1 := D1 * r1 - a1 * r2 - a5 * r5
  let L2 := D2 * r2 - a2 * D1 * r3 - a1 * a5 * r5
  let L3 := D3 * r3 - a3 * D2 * r4 - a1 * a2 * a5 * r5
  let L4 := D4 * r4 - (a4 * D3 + a1 * a2 * a3 * a5) * r5
  have s1 : 0 ≤ L1 * L1 * D1⁻¹ := mul_nonneg (sq_nonneg L1) (inv_nonneg_of_pos hD1_pos)
  have s2 : 0 ≤ L2 * L2 * (D1 * D2)⁻¹ := mul_nonneg (sq_nonneg L2) (inv_nonneg_of_pos (mul_pos hD1_pos hD2_pos))
  have s3 : 0 ≤ L3 * L3 * (D2 * D3)⁻¹ := mul_nonneg (sq_nonneg L3) (inv_nonneg_of_pos (mul_pos hD2_pos hD3_pos))
  have s4 : 0 ≤ L4 * L4 * (D3 * D4)⁻¹ := mul_nonneg (sq_nonneg L4) (inv_nonneg_of_pos (mul_pos hD3_pos hD4_pos))
  have s5 : 0 ≤ (D5 * D4⁻¹) * (r5 * r5) := mul_nonneg (mul_nonneg hD5_nn (inv_nonneg_of_pos hD4_pos)) (sq_nonneg r5)
  have hnn : 0 ≤ L1 * L1 * D1⁻¹ + L2 * L2 * (D1 * D2)⁻¹ + L3 * L3 * (D2 * D3)⁻¹ +
      L4 * L4 * (D3 * D4)⁻¹ + (D5 * D4⁻¹) * (r5 * r5) := by grind
  have hQ_nn : 0 ≤ lam * (r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 + r5 * r5) -
      2 * (a1 * r1 * r2 + a2 * r2 * r3 + a3 * r3 * r4 + a4 * r4 * r5 + a5 * r5 * r1) := by
    rw [hchol]; exact hnn
  grind

end CyclicCholesky

/-! ## Section 5: Main Theorems — Conjecture 2 for All Rank-One Projectors in Arbitrary Dimension -/

section MainTheorems

variable {K : Type} [RealSqrtField K] {H : Type} [ComplexInnerSpace K H]

/-- Linear combination of five vectors in `H`. -/
def lincomb5 (c0 c1 c2 c3 c4 : Cx K) (u0 u1 u2 u3 u4 : H) : H :=
  hadd (K := K) (hsmul (K := K) c0 u0)
    (hadd (K := K) (hsmul (K := K) c1 u1)
      (hadd (K := K) (hsmul (K := K) c2 u2)
        (hadd (K := K) (hsmul (K := K) c3 u3) (hsmul (K := K) c4 u4))))

/-- Inner product of `lincomb5` with any vector `ψ ∈ H`. -/
theorem hip_lincomb5_left (c0 c1 c2 c3 c4 : Cx K) (u0 u1 u2 u3 u4 ψ : H) :
    hip (K := K) (lincomb5 (K := K) c0 c1 c2 c3 c4 u0 u1 u2 u3 u4) ψ =
    Cx.conj c0 * hip (K := K) u0 ψ + Cx.conj c1 * hip (K := K) u1 ψ +
    Cx.conj c2 * hip (K := K) u2 ψ + Cx.conj c3 * hip (K := K) u3 ψ +
    Cx.conj c4 * hip (K := K) u4 ψ := by
  unfold lincomb5
  simp only [hip_add_left, hip_smul_left]
  apply Cx.ext <;> simp <;> grind

/-- Exact squared norm of a 5-vector linear combination along a 5-star cycle
    (where non-adjacent pairs in the 5-star are orthogonal). -/
theorem normSq_lincomb5_star (c0 c1 c2 c3 c4 : Cx K) (u0 u1 u2 u3 u4 : H)
    (hn0 : hnormSq (K := K) u0 = 1) (hn1 : hnormSq (K := K) u1 = 1)
    (hn2 : hnormSq (K := K) u2 = 1) (hn3 : hnormSq (K := K) u3 = 1)
    (hn4 : hnormSq (K := K) u4 = 1)
    (h02 : hip (K := K) u0 u2 = 0) (h03 : hip (K := K) u0 u3 = 0)
    (h13 : hip (K := K) u1 u3 = 0) (h14 : hip (K := K) u1 u4 = 0)
    (h24 : hip (K := K) u2 u4 = 0) :
    hnormSq (K := K) (lincomb5 (K := K) c0 c1 c2 c3 c4 u0 u1 u2 u3 u4) =
    Cx.normSq c0 + Cx.normSq c1 + Cx.normSq c2 + Cx.normSq c3 + Cx.normSq c4 +
    2 * ((Cx.conj c0 * c1 * hip (K := K) u0 u1).re +
         (Cx.conj c1 * c2 * hip (K := K) u1 u2).re +
         (Cx.conj c2 * c3 * hip (K := K) u2 u3).re +
         (Cx.conj c3 * c4 * hip (K := K) u3 u4).re +
         (Cx.conj c4 * c0 * hip (K := K) u4 u0).re) := by
  unfold hnormSq lincomb5
  simp only [hip_add_left, hip_add_right, hip_smul_left, hip_smul_right]
  rw [hip_conj_symm (K := K) u0 u1, hip_conj_symm (K := K) u1 u2,
      hip_conj_symm (K := K) u2 u3, hip_conj_symm (K := K) u3 u4,
      hip_conj_symm (K := K) u4 u0,
      hip_conj_symm (K := K) u0 u2, hip_conj_symm (K := K) u0 u3,
      hip_conj_symm (K := K) u1 u3, hip_conj_symm (K := K) u1 u4,
      hip_conj_symm (K := K) u2 u4]
  rw [h02, h03, h13, h14, h24]
  have hi0 := ComplexInnerSpace.ip_self_im (K := K) u0
  have hi1 := ComplexInnerSpace.ip_self_im (K := K) u1
  have hi2 := ComplexInnerSpace.ip_self_im (K := K) u2
  have hi3 := ComplexInnerSpace.ip_self_im (K := K) u3
  have hi4 := ComplexInnerSpace.ip_self_im (K := K) u4
  have hr0 : (hip (K := K) u0 u0).re = 1 := hn0
  have hr1 : (hip (K := K) u1 u1).re = 1 := hn1
  have hr2 : (hip (K := K) u2 u2).re = 1 := hn2
  have hr3 : (hip (K := K) u3 u3).re = 1 := hn3
  have hr4 : (hip (K := K) u4 u4).re = 1 := hn4
  simp; grind

/-- Degenerate path lemma: if a 5-star has one zero edge `⟨u₁, u₂⟩ = 0`, then its real
    cyclic quadratic form satisfies `2 ∑ |gⱼ| rⱼ rⱼ₊₁ ≤ ∑ rⱼ²` (by phase gauging along the path). -/
theorem degenerate_zero_edge_u12 (u0 u1 u2 u3 u4 : H) (r0 r1 r2 r3 r4 : K)
    (hn0 : hnormSq (K := K) u0 = 1) (hn1 : hnormSq (K := K) u1 = 1)
    (hn2 : hnormSq (K := K) u2 = 1) (hn3 : hnormSq (K := K) u3 = 1)
    (hn4 : hnormSq (K := K) u4 = 1)
    (h02 : hip (K := K) u0 u2 = 0) (h03 : hip (K := K) u0 u3 = 0)
    (h13 : hip (K := K) u1 u3 = 0) (h14 : hip (K := K) u1 u4 = 0)
    (h24 : hip (K := K) u2 u4 = 0)
    (h12 : hip (K := K) u1 u2 = 0) :
    2 * (Cx.abs (hip (K := K) u0 u1) * r0 * r1 +
         Cx.abs (hip (K := K) u1 u2) * r1 * r2 +
         Cx.abs (hip (K := K) u2 u3) * r2 * r3 +
         Cx.abs (hip (K := K) u3 u4) * r3 * r4 +
         Cx.abs (hip (K := K) u4 u0) * r4 * r0) ≤
    r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 := by
  let g0 := hip (K := K) u0 u1
  let g2 := hip (K := K) u2 u3
  let g3 := hip (K := K) u3 u4
  let g4 := hip (K := K) u4 u0
  -- Gauge unit phases sequentially along the 5-vertex path `u2 - u3 - u4 - u0 - u1`:
  let ω2 : Cx K := 1
  let ω3 : Cx K := -(Cx.conj (Cx.unitPhase g2)) * ω2
  let ω4 : Cx K := -(Cx.conj (Cx.unitPhase g3)) * ω3
  let ω0 : Cx K := -(Cx.conj (Cx.unitPhase g4)) * ω4
  let ω1 : Cx K := -(Cx.conj (Cx.unitPhase g0)) * ω0
  have hnω2 : Cx.normSq ω2 = 1 := by simp [ω2]; grind
  have hnω3 : Cx.normSq ω3 = 1 := by
    have hp := Cx.normSq_unitPhase g2
    have h1 := Cx.normSq_mul (-(Cx.conj (Cx.unitPhase g2))) ω2
    have h2 : Cx.normSq (-(Cx.conj (Cx.unitPhase g2))) = Cx.normSq (Cx.unitPhase g2) := by
      simp; grind
    rw [show ω3 = -(Cx.conj (Cx.unitPhase g2)) * ω2 from rfl, h1, h2, hp, hnω2]; grind
  have hnω4 : Cx.normSq ω4 = 1 := by
    have hp := Cx.normSq_unitPhase g3
    have h1 := Cx.normSq_mul (-(Cx.conj (Cx.unitPhase g3))) ω3
    have h2 : Cx.normSq (-(Cx.conj (Cx.unitPhase g3))) = Cx.normSq (Cx.unitPhase g3) := by
      simp; grind
    rw [show ω4 = -(Cx.conj (Cx.unitPhase g3)) * ω3 from rfl, h1, h2, hp, hnω3]; grind
  have hnω0 : Cx.normSq ω0 = 1 := by
    have hp := Cx.normSq_unitPhase g4
    have h1 := Cx.normSq_mul (-(Cx.conj (Cx.unitPhase g4))) ω4
    have h2 : Cx.normSq (-(Cx.conj (Cx.unitPhase g4))) = Cx.normSq (Cx.unitPhase g4) := by
      simp; grind
    rw [show ω0 = -(Cx.conj (Cx.unitPhase g4)) * ω4 from rfl, h1, h2, hp, hnω4]; grind
  have hnω1 : Cx.normSq ω1 = 1 := by
    have hp := Cx.normSq_unitPhase g0
    have h1 := Cx.normSq_mul (-(Cx.conj (Cx.unitPhase g0))) ω0
    have h2 : Cx.normSq (-(Cx.conj (Cx.unitPhase g0))) = Cx.normSq (Cx.unitPhase g0) := by
      simp; grind
    rw [show ω1 = -(Cx.conj (Cx.unitPhase g0)) * ω0 from rfl, h1, h2, hp, hnω0]; grind
  -- Helper: for any `ω` with `|ω|² = 1` and `g`, `Re(conj(r*ω) * (r' * (-(conj(unitPhase g)) * ω)) * g) = -(|g| * r * r')`.
  have hedge : ∀ (ω g : Cx K) (ra rb : K), Cx.normSq ω = 1 →
      (Cx.conj (Cx.ofReal ra * ω) * (Cx.ofReal rb * (-(Cx.conj (Cx.unitPhase g)) * ω)) * g).re =
      -(Cx.abs g * ra * rb) := by
    intro ω g ra rb hω
    have hcu := Cx.conj_unitPhase_mul g
    have hcre : (Cx.conj (Cx.unitPhase g) * g).re = Cx.abs g := by rw [hcu]; rfl
    have hcim : (Cx.conj (Cx.unitPhase g) * g).im = 0 := by rw [hcu]; rfl
    simp only [Cx.normSq_def] at hω
    simp only [Cx.mul_re, Cx.mul_im, Cx.conj_re, Cx.conj_im, Cx.ofReal_re, Cx.ofReal_im,
               Cx.neg_re, Cx.neg_im] at hcre hcim ⊢
    grind
  let c0 := Cx.ofReal r0 * ω0
  let c1 := Cx.ofReal r1 * ω1
  let c2 := Cx.ofReal r2 * ω2
  let c3 := Cx.ofReal r3 * ω3
  let c4 := Cx.ofReal r4 * ω4
  have hnn := ComplexInnerSpace.ip_self_nonneg (K := K) (lincomb5 (K := K) c0 c1 c2 c3 c4 u0 u1 u2 u3 u4)
  have hexp := normSq_lincomb5_star (K := K) c0 c1 c2 c3 c4 u0 u1 u2 u3 u4
    hn0 hn1 hn2 hn3 hn4 h02 h03 h13 h14 h24
  have hc0 : Cx.normSq c0 = r0 * r0 := by
    rw [show c0 = Cx.ofReal r0 * ω0 from rfl, Cx.normSq_mul, hnω0]; simp; grind
  have hc1 : Cx.normSq c1 = r1 * r1 := by
    rw [show c1 = Cx.ofReal r1 * ω1 from rfl, Cx.normSq_mul, hnω1]; simp; grind
  have hc2 : Cx.normSq c2 = r2 * r2 := by
    rw [show c2 = Cx.ofReal r2 * ω2 from rfl, Cx.normSq_mul, hnω2]; simp; grind
  have hc3 : Cx.normSq c3 = r3 * r3 := by
    rw [show c3 = Cx.ofReal r3 * ω3 from rfl, Cx.normSq_mul, hnω3]; simp; grind
  have hc4 : Cx.normSq c4 = r4 * r4 := by
    rw [show c4 = Cx.ofReal r4 * ω4 from rfl, Cx.normSq_mul, hnω4]; simp; grind
  have he0 := hedge ω0 g0 r0 r1 hnω0
  have he2 := hedge ω2 g2 r2 r3 hnω2
  have he3 := hedge ω3 g3 r3 r4 hnω3
  have he4 := hedge ω4 g4 r4 r0 hnω4
  have h12_abs : Cx.abs (hip (K := K) u1 u2) = 0 := by
    rw [h12]; unfold Cx.abs
    have h0 : Cx.normSq (0 : Cx K) = 0 := by simp; grind
    rw [h0]; exact sqrt_zero
  have h12_re : (Cx.conj c1 * c2 * hip (K := K) u1 u2).re = 0 := by
    rw [h12]; simp; grind
  rw [hc0, hc1, hc2, hc3, hc4, he0, he2, he3, he4, h12_re] at hexp
  rw [h12_abs]
  unfold hnormSq at hexp
  grind

/-- Symmetric degenerate path lemma when `⟨u₄, u₀⟩ = 0` (obtained by cyclic shift `uᵢ ↦ uᵢ₊₃`). -/
theorem degenerate_zero_edge_u40 (u0 u1 u2 u3 u4 : H) (r0 r1 r2 r3 r4 : K)
    (hn0 : hnormSq (K := K) u0 = 1) (hn1 : hnormSq (K := K) u1 = 1)
    (hn2 : hnormSq (K := K) u2 = 1) (hn3 : hnormSq (K := K) u3 = 1)
    (hn4 : hnormSq (K := K) u4 = 1)
    (h02 : hip (K := K) u0 u2 = 0) (h03 : hip (K := K) u0 u3 = 0)
    (h13 : hip (K := K) u1 u3 = 0) (h14 : hip (K := K) u1 u4 = 0)
    (h24 : hip (K := K) u2 u4 = 0)
    (h40 : hip (K := K) u4 u0 = 0) :
    2 * (Cx.abs (hip (K := K) u0 u1) * r0 * r1 +
         Cx.abs (hip (K := K) u1 u2) * r1 * r2 +
         Cx.abs (hip (K := K) u2 u3) * r2 * r3 +
         Cx.abs (hip (K := K) u3 u4) * r3 * r4 +
         Cx.abs (hip (K := K) u4 u0) * r4 * r0) ≤
    r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 := by
  have h30 : hip (K := K) u3 u0 = 0 := by rw [hip_conj_symm (K := K) u0 u3, h03]; apply Cx.ext <;> simp <;> grind
  have h31 : hip (K := K) u3 u1 = 0 := by rw [hip_conj_symm (K := K) u1 u3, h13]; apply Cx.ext <;> simp <;> grind
  have h41 : hip (K := K) u4 u1 = 0 := by rw [hip_conj_symm (K := K) u1 u4, h14]; apply Cx.ext <;> simp <;> grind
  have h42 : hip (K := K) u4 u2 = 0 := by rw [hip_conj_symm (K := K) u2 u4, h24]; apply Cx.ext <;> simp <;> grind
  have h20 : hip (K := K) u2 u0 = 0 := by rw [hip_conj_symm (K := K) u0 u2, h02]; apply Cx.ext <;> simp <;> grind
  have h := degenerate_zero_edge_u12 (K := K) u3 u4 u0 u1 u2 r3 r4 r0 r1 r2
    hn3 hn4 hn0 hn1 hn2 h30 h31 h41 h42 h02 h40
  grind

/-- **5-Star Pentagon Bound (Single-Index Form)**:
    For any 5 unit vectors `(u₀, u₁, u₂, u₃, u₄)` in an arbitrary complex inner product space `H`
    ordered along the 5-star cycle (so non-adjacent pairs in the 5-star are orthogonal),
    if `|⟨u₀, u₁⟩|²` is minimal among the five chord overlaps `xⱼ = |⟨uⱼ, uⱼ₊₁⟩|²`, then for
    EVERY unit vector `ψ ∈ H`:
      `∑_{j=0}^4 |⟨uⱼ, ψ⟩|² - 2 ≤ √(x₁(1 - x₁) · x₄(1 - x₄))`. -/
theorem kcbs_star_bound (u0 u1 u2 u3 u4 ψ : H)
    (hn0 : hnormSq (K := K) u0 = 1) (hn1 : hnormSq (K := K) u1 = 1)
    (hn2 : hnormSq (K := K) u2 = 1) (hn3 : hnormSq (K := K) u3 = 1)
    (hn4 : hnormSq (K := K) u4 = 1) (hnψ : hnormSq (K := K) ψ = 1)
    (h02 : hip (K := K) u0 u2 = 0) (h03 : hip (K := K) u0 u3 = 0)
    (h13 : hip (K := K) u1 u3 = 0) (h14 : hip (K := K) u1 u4 = 0)
    (h24 : hip (K := K) u2 u4 = 0)
    (hmin1 : Cx.normSq (hip (K := K) u0 u1) ≤ Cx.normSq (hip (K := K) u1 u2))
    (hmin4 : Cx.normSq (hip (K := K) u0 u1) ≤ Cx.normSq (hip (K := K) u4 u0)) :
    Cx.normSq (hip (K := K) u0 ψ) + Cx.normSq (hip (K := K) u1 ψ) +
    Cx.normSq (hip (K := K) u2 ψ) + Cx.normSq (hip (K := K) u3 ψ) +
    Cx.normSq (hip (K := K) u4 ψ) - 2 ≤
    RealSqrtField.sqrt (Cx.normSq (hip (K := K) u1 u2) * (1 - Cx.normSq (hip (K := K) u1 u2))) *
    RealSqrtField.sqrt (Cx.normSq (hip (K := K) u4 u0) * (1 - Cx.normSq (hip (K := K) u4 u0))) := by
  let g0 := hip (K := K) u0 u1
  let g1 := hip (K := K) u1 u2
  let g2 := hip (K := K) u2 u3
  let g3 := hip (K := K) u3 u4
  let g4 := hip (K := K) u4 u0
  let a1 := Cx.abs g0; let a2 := Cx.abs g1; let a3 := Cx.abs g2; let a4 := Cx.abs g3; let a5 := Cx.abs g4
  let x1 := Cx.normSq g0; let x2 := Cx.normSq g1; let x3 := Cx.normSq g2; let x4 := Cx.normSq g3; let x5 := Cx.normSq g4
  have ha1_sq : a1 * a1 = x1 := Cx.sq_abs g0
  have ha2_sq : a2 * a2 = x2 := Cx.sq_abs g1
  have ha3_sq : a3 * a3 = x3 := Cx.sq_abs g2
  have ha4_sq : a4 * a4 = x4 := Cx.sq_abs g3
  have ha5_sq : a5 * a5 = x5 := Cx.sq_abs g4
  have ha1_nn : 0 ≤ a1 := RealSqrtField.sqrt_nonneg _
  have ha2_nn : 0 ≤ a2 := RealSqrtField.sqrt_nonneg _
  have ha3_nn : 0 ≤ a3 := RealSqrtField.sqrt_nonneg _
  have ha4_nn : 0 ≤ a4 := RealSqrtField.sqrt_nonneg _
  have ha5_nn : 0 ≤ a5 := RealSqrtField.sqrt_nonneg _
  have hx1_nn : 0 ≤ x1 := Cx.normSq_nonneg g0
  have hx2_nn : 0 ≤ x2 := Cx.normSq_nonneg g1
  have hx3_nn : 0 ≤ x3 := Cx.normSq_nonneg g2
  have hx4_nn : 0 ≤ x4 := Cx.normSq_nonneg g3
  have hx5_nn : 0 ≤ x5 := Cx.normSq_nonneg g4
  have hx1_le1 : x1 ≤ 1 := by have := cauchy_schwarz (K := K) u0 u1; rw [hn0, hn1] at this; grind
  have hx2_le1 : x2 ≤ 1 := by have := cauchy_schwarz (K := K) u1 u2; rw [hn1, hn2] at this; grind
  have hx3_le1 : x3 ≤ 1 := by have := cauchy_schwarz (K := K) u2 u3; rw [hn2, hn3] at this; grind
  have hx4_le1 : x4 ≤ 1 := by have := cauchy_schwarz (K := K) u3 u4; rw [hn3, hn4] at this; grind
  have hx5_le1 : x5 ≤ 1 := by have := cauchy_schwarz (K := K) u4 u0; rw [hn4, hn0] at this; grind
  -- Symmetry orthogonalities needed for all five 4-vector minors:
  have h30 : hip (K := K) u3 u0 = 0 := by rw [hip_conj_symm (K := K) u0 u3, h03]; apply Cx.ext <;> simp <;> grind
  have h31 : hip (K := K) u3 u1 = 0 := by rw [hip_conj_symm (K := K) u1 u3, h13]; apply Cx.ext <;> simp <;> grind
  have h41 : hip (K := K) u4 u1 = 0 := by rw [hip_conj_symm (K := K) u1 u4, h14]; apply Cx.ext <;> simp <;> grind
  have h42 : hip (K := K) u4 u2 = 0 := by rw [hip_conj_symm (K := K) u2 u4, h24]; apply Cx.ext <;> simp <;> grind
  have h20 : hip (K := K) u2 u0 = 0 := by rw [hip_conj_symm (K := K) u0 u2, h02]; apply Cx.ext <;> simp <;> grind
  -- Five 4-vector principal minors `d_k = (1 - x_k)(1 - x_{k+2}) - x_{k+1} ≥ 0`:
  have hd1 : 0 ≤ (1 - x1) * (1 - x3) - x2 :=
    four_vector_minor (K := K) u0 u1 u2 u3 hn0 hn1 hn2 hn3 h02 h03 h13
  have hd2 : 0 ≤ (1 - x2) * (1 - x4) - x3 :=
    four_vector_minor (K := K) u1 u2 u3 u4 hn1 hn2 hn3 hn4 h13 h14 h24
  have hd3 : 0 ≤ (1 - x3) * (1 - x5) - x4 :=
    four_vector_minor (K := K) u2 u3 u4 u0 hn2 hn3 hn4 hn0 h24 h20 h30
  have hd4 : 0 ≤ (1 - x4) * (1 - x1) - x5 :=
    four_vector_minor (K := K) u3 u4 u0 u1 hn3 hn4 hn0 hn1 h30 h31 h41
  have hd5 : 0 ≤ (1 - x5) * (1 - x2) - x1 :=
    four_vector_minor (K := K) u4 u0 u1 u2 hn4 hn0 hn1 hn2 h41 h42 h02
  -- Define `T = √(x2(1-x2)) * √(x5(1-x5)) = √(x2(1-x2) x5(1-x5))`:
  let T : K := RealSqrtField.sqrt (x2 * (1 - x2)) * RealSqrtField.sqrt (x5 * (1 - x5))
  have hT_eq : T = RealSqrtField.sqrt (x2 * (1 - x2) * x5 * (1 - x5)) := by
    have h1 : 0 ≤ x2 * (1 - x2) := mul_nonneg hx2_nn (by grind)
    have h2 : 0 ≤ x5 * (1 - x5) := mul_nonneg hx5_nn (by grind)
    have hm := sqrt_mul h1 h2
    have hassoc : x2 * (1 - x2) * (x5 * (1 - x5)) = x2 * (1 - x2) * x5 * (1 - x5) := by grind
    show RealSqrtField.sqrt (x2 * (1 - x2)) * RealSqrtField.sqrt (x5 * (1 - x5)) = _
    rw [← hm, hassoc]
  have hT_nn : 0 ≤ T := mul_nonneg (RealSqrtField.sqrt_nonneg _) (RealSqrtField.sqrt_nonneg _)
  -- Set `c_j = ⟨u_j, ψ⟩`, `r_j = |c_j|`, `S = ∑ |c_j|² = ∑ r_j²`:
  let c0 := hip (K := K) u0 ψ
  let c1 := hip (K := K) u1 ψ
  let c2 := hip (K := K) u2 ψ
  let c3 := hip (K := K) u3 ψ
  let c4 := hip (K := K) u4 ψ
  let r0 := Cx.abs c0; let r1 := Cx.abs c1; let r2 := Cx.abs c2; let r3 := Cx.abs c3; let r4 := Cx.abs c4
  let S : K := Cx.normSq c0 + Cx.normSq c1 + Cx.normSq c2 + Cx.normSq c3 + Cx.normSq c4
  have hS_eq : S = r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4 := by
    have e0 := Cx.sq_abs c0; have e1 := Cx.sq_abs c1; have e2 := Cx.sq_abs c2
    have e3 := Cx.sq_abs c3; have e4 := Cx.sq_abs c4
    grind
  have hS_nn : 0 ≤ S := by
    have := Cx.normSq_nonneg c0; have := Cx.normSq_nonneg c1; have := Cx.normSq_nonneg c2
    have := Cx.normSq_nonneg c3; have := Cx.normSq_nonneg c4; grind
  -- Step 1: `S² ≤ ‖w‖²` where `w = ∑ c_j u_j` (by Cauchy–Schwarz on `⟨w, ψ⟩ = S`)!
  let w : H := lincomb5 (K := K) c0 c1 c2 c3 c4 u0 u1 u2 u3 u4
  have hip_wψ : hip (K := K) w ψ = Cx.ofReal S := by
    rw [hip_lincomb5_left]
    apply Cx.ext <;> simp [c0, c1, c2, c3, c4, S] <;> grind
  have hS2_le_w : S * S ≤ hnormSq (K := K) w := by
    have hcs := cauchy_schwarz (K := K) w ψ
    rw [hip_wψ, hnψ] at hcs
    simp at hcs
    grind
  -- Step 2: `‖w‖² ≤ S + 2 ∑ a_j r_j r_{j+1}` (by triangle inequality on `normSq_lincomb5_star`)!
  have hw_le_real : hnormSq (K := K) w ≤
      S + 2 * (a1 * r0 * r1 + a2 * r1 * r2 + a3 * r2 * r3 + a4 * r3 * r4 + a5 * r4 * r0) := by
    have hexp := normSq_lincomb5_star (K := K) c0 c1 c2 c3 c4 u0 u1 u2 u3 u4
      hn0 hn1 hn2 hn3 hn4 h02 h03 h13 h14 h24
    have htri : ∀ (ca cb g : Cx K), (Cx.conj ca * cb * g).re ≤ Cx.abs g * Cx.abs ca * Cx.abs cb := by
      intro ca cb g
      have h1 := Cx.re_mul_le_abs_mul (Cx.conj ca * cb) g
      have h2 : Cx.abs (Cx.conj ca * cb) = Cx.abs ca * Cx.abs cb := by
        unfold Cx.abs
        rw [Cx.normSq_mul, Cx.normSq_conj, sqrt_mul (Cx.normSq_nonneg ca) (Cx.normSq_nonneg cb)]
      grind
    have t0 := htri c0 c1 g0
    have t1 := htri c1 c2 g1
    have t2 := htri c2 c3 g2
    have t3 := htri c3 c4 g3
    have t4 := htri c4 c0 g4
    grind
  -- Step 3: `2 ∑ a_j r_j r_{j+1} ≤ (1 + T) * S` (splitting nondegenerate vs degenerate `T = 0`)!
  have hquad : 2 * (a1 * r0 * r1 + a2 * r1 * r2 + a3 * r2 * r3 + a4 * r3 * r4 + a5 * r4 * r0) ≤
      (1 + T) * S := by
    rw [hS_eq]
    by_cases hx2_0 : x2 = 0
    · have hg1_0 : hip (K := K) u1 u2 = 0 := Cx.eq_zero_of_normSq_eq_zero hx2_0
      have hdeg := degenerate_zero_edge_u12 (K := K) u0 u1 u2 u3 u4 r0 r1 r2 r3 r4
        hn0 hn1 hn2 hn3 hn4 h02 h03 h13 h14 h24 hg1_0
      have hTS : 0 ≤ T * (r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4) :=
        mul_nonneg hT_nn (by rw [← hS_eq]; exact hS_nn)
      grind
    · by_cases hx2_1 : x2 = 1
      · -- `x2 = 1` forces `x1 = 0`, `x3 = 0`, `x4 + x5 ≤ 1` → direct 4-square SOS!
        have hx1_0 : x1 = 0 := by
          have h1 : (1 - x1) * (1 - x3) ≤ 1 - x1 := by
            have := mul_le_mul_of_nonneg_left (show 1 - x3 ≤ 1 by grind) (show 0 ≤ 1 - x1 by grind); grind
          grind
        have hx3_0 : x3 = 0 := by
          have h1 : (1 - x1) * (1 - x3) ≤ 1 - x3 := by
            have := mul_le_mul_of_nonneg_right (show 1 - x1 ≤ 1 by grind) (show 0 ≤ 1 - x3 by grind); grind
          grind
        have ha1_0 : a1 = 0 := by show RealSqrtField.sqrt x1 = 0; rw [hx1_0]; exact sqrt_zero
        have ha2_1 : a2 = 1 := by show RealSqrtField.sqrt x2 = 1; rw [hx2_1]; exact sqrt_one
        have ha3_0 : a3 = 0 := by show RealSqrtField.sqrt x3 = 0; rw [hx3_0]; exact sqrt_zero
        have hx45 : x4 + x5 ≤ 1 := by rw [hx1_0] at hd4; grind
        have hsos : (r1 - r2) * (r1 - r2) + (r3 - a4 * r4) * (r3 - a4 * r4) +
            (r0 - a5 * r4) * (r0 - a5 * r4) + (1 - x4 - x5) * (r4 * r4) =
            (r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4) -
            2 * (a1 * r0 * r1 + a2 * r1 * r2 + a3 * r2 * r3 + a4 * r3 * r4 + a5 * r4 * r0) := by
          rw [ha1_0, ha2_1, ha3_0]; grind
        have hpos : 0 ≤ (r1 - r2) * (r1 - r2) + (r3 - a4 * r4) * (r3 - a4 * r4) +
            (r0 - a5 * r4) * (r0 - a5 * r4) + (1 - x4 - x5) * (r4 * r4) := by
          have s1 := sq_nonneg (r1 - r2)
          have s2 := sq_nonneg (r3 - a4 * r4)
          have s3 := sq_nonneg (r0 - a5 * r4)
          have s4 := mul_nonneg (show 0 ≤ 1 - x4 - x5 by grind) (sq_nonneg r4)
          grind
        have hTS : 0 ≤ T * (r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4) :=
          mul_nonneg hT_nn (by rw [← hS_eq]; exact hS_nn)
        grind
      · by_cases hx5_0 : x5 = 0
        · have hg4_0 : hip (K := K) u4 u0 = 0 := Cx.eq_zero_of_normSq_eq_zero hx5_0
          have hdeg := degenerate_zero_edge_u40 (K := K) u0 u1 u2 u3 u4 r0 r1 r2 r3 r4
            hn0 hn1 hn2 hn3 hn4 h02 h03 h13 h14 h24 hg4_0
          have hTS : 0 ≤ T * (r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4) :=
            mul_nonneg hT_nn (by rw [← hS_eq]; exact hS_nn)
          grind
        · by_cases hx5_1 : x5 = 1
          · -- `x5 = 1` forces `x4 = 0`, `x1 = 0`, `x2 + x3 ≤ 1` → direct 4-square SOS!
            have hx4_0 : x4 = 0 := by
              have h1 : (1 - x4) * (1 - x1) ≤ 1 - x4 := by
                have := mul_le_mul_of_nonneg_left (show 1 - x1 ≤ 1 by grind) (show 0 ≤ 1 - x4 by grind); grind
              grind
            have hx1_0 : x1 = 0 := by
              have h1 : (1 - x4) * (1 - x1) ≤ 1 - x1 := by
                have := mul_le_mul_of_nonneg_right (show 1 - x4 ≤ 1 by grind) (show 0 ≤ 1 - x1 by grind); grind
              grind
            have ha4_0 : a4 = 0 := by show RealSqrtField.sqrt x4 = 0; rw [hx4_0]; exact sqrt_zero
            have ha5_1 : a5 = 1 := by show RealSqrtField.sqrt x5 = 1; rw [hx5_1]; exact sqrt_one
            have ha1_0 : a1 = 0 := by show RealSqrtField.sqrt x1 = 0; rw [hx1_0]; exact sqrt_zero
            have hx23 : x2 + x3 ≤ 1 := by rw [hx4_0] at hd2; grind
            have hsos : (r4 - r0) * (r4 - r0) + (r1 - a2 * r2) * (r1 - a2 * r2) +
                (r3 - a3 * r2) * (r3 - a3 * r2) + (1 - x2 - x3) * (r2 * r2) =
                (r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4) -
                2 * (a1 * r0 * r1 + a2 * r1 * r2 + a3 * r2 * r3 + a4 * r3 * r4 + a5 * r4 * r0) := by
              rw [ha4_0, ha5_1, ha1_0]; grind
            have hpos : 0 ≤ (r4 - r0) * (r4 - r0) + (r1 - a2 * r2) * (r1 - a2 * r2) +
                (r3 - a3 * r2) * (r3 - a3 * r2) + (1 - x2 - x3) * (r2 * r2) := by
              have s1 := sq_nonneg (r4 - r0)
              have s2 := sq_nonneg (r1 - a2 * r2)
              have s3 := sq_nonneg (r3 - a3 * r2)
              have s4 := mul_nonneg (show 0 ≤ 1 - x2 - x3 by grind) (sq_nonneg r2)
              grind
            have hTS : 0 ≤ T * (r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 + r4 * r4) :=
              mul_nonneg hT_nn (by rw [← hS_eq]; exact hS_nn)
            grind
          · -- **Main Nondegenerate Case**: `x2, x5 ∈ (0, 1)`, so `T > 0` and `λ = 1 + T > 1`!
            have hx2_pos : 0 < x2 := by grind
            have hx2_lt1 : x2 < 1 := by grind
            have hx5_pos : 0 < x5 := by grind
            have hx5_lt1 : x5 < 1 := by grind
            have hT_pos : 0 < T := by
              rw [hT_eq]
              have hprod : 0 < x2 * (1 - x2) * x5 * (1 - x5) :=
                mul_pos (mul_pos (mul_pos hx2_pos (by grind)) hx5_pos) (by grind)
              exact sqrt_pos_of_pos hprod
            have hchar : 0 ≤ charPoly5 (1 + T) (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) := by
              rw [ha1_sq, ha2_sq, ha3_sq, ha4_sq, ha5_sq, hT_eq]
              exact five_cycle_char_poly_nonneg hx1_nn hx3_nn hx4_nn
                hx2_pos hx2_lt1 hx5_pos hx5_lt1 hmin1 hmin4 (by grind) (by grind) (by grind)
            exact five_cycle_quad_nonneg_of_gt_one (by grind) ha1_nn ha2_nn ha3_nn ha4_nn ha5_nn
              (by rw [ha1_sq]; exact hx1_le1) (by rw [ha3_sq]; exact hx3_le1)
              (by rw [ha1_sq, ha2_sq, ha3_sq]; exact hd1) hchar
  -- Step 4: Combine `S² ≤ ‖w‖² ≤ (2 + T) * S` to conclude `S - 2 ≤ T`!
  have hS2_le : S * S ≤ (2 + T) * S := by
    have h1 : S + 2 * (a1 * r0 * r1 + a2 * r1 * r2 + a3 * r2 * r3 + a4 * r3 * r4 + a5 * r4 * r0) ≤
        S + (1 + T) * S := by grind
    have h2 : S + (1 + T) * S = (2 + T) * S := by grind
    have h3 : hnormSq (K := K) w ≤ (2 + T) * S := by
      rw [← h2]; exact Std.IsPreorder.le_trans _ _ _ hw_le_real h1
    exact Std.IsPreorder.le_trans _ _ _ hS2_le_w h3
  by_cases hS0 : S = 0
  · show S - 2 ≤ T
    rw [hS0]
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
    grind
  · have hS_pos : 0 < S := by grind
    have hmul : S * S ≤ S * (2 + T) := by grind
    have hle := le_of_mul_le_mul_left hS_pos hmul
    show S - 2 ≤ T; grind

/-- Chord overlap `z_i = |⟨v_i, v_{i+2}⟩|²` of an orthogonal pentagon `(v : Fin 5 → H)`. -/
def chordOverlap (v : Fin 5 → H) (i : Fin 5) : K :=
  Cx.normSq (hip (K := K) (v i) (v (i + 2)))

/-- Chord measurement-order score `T_i = √(z_i (1 - z_i)) = ‖[P_i, P_{i+2}]‖_op`. -/
def chordOrderScore (v : Fin 5 → H) (i : Fin 5) : K :=
  RealSqrtField.sqrt (chordOverlap (K := K) v i * (1 - chordOverlap (K := K) v i))

/-- Sum of expectation values `⟨ψ | ∑_{i=0}^4 P_i | ψ⟩ = ∑_{i=0}^4 |⟨v_i, ψ⟩|²`. -/
def pentagonExpectation (v : Fin 5 → H) (ψ : H) : K :=
  Cx.normSq (hip (K := K) (v 0) ψ) + Cx.normSq (hip (K := K) (v 1) ψ) +
  Cx.normSq (hip (K := K) (v 2) ψ) + Cx.normSq (hip (K := K) (v 3) ψ) +
  Cx.normSq (hip (K := K) (v 4) ψ)

/-- Maximum of five elements in a linear order. -/
noncomputable def max5 (a0 a1 a2 a3 a4 : K) : K :=
  let m01 := if a0 ≤ a1 then a1 else a0
  let m23 := if a2 ≤ a3 then a3 else a2
  let m03 := if m01 ≤ m23 then m23 else m01
  if m03 ≤ a4 then a4 else m03

theorem le_max5_0 (a0 a1 a2 a3 a4 : K) : a0 ≤ max5 a0 a1 a2 a3 a4 := by
  unfold max5; dsimp only; split <;> split <;> split <;> split <;> grind
theorem le_max5_1 (a0 a1 a2 a3 a4 : K) : a1 ≤ max5 a0 a1 a2 a3 a4 := by
  unfold max5; dsimp only; split <;> split <;> split <;> split <;> grind
theorem le_max5_2 (a0 a1 a2 a3 a4 : K) : a2 ≤ max5 a0 a1 a2 a3 a4 := by
  unfold max5; dsimp only; split <;> split <;> split <;> split <;> grind
theorem le_max5_3 (a0 a1 a2 a3 a4 : K) : a3 ≤ max5 a0 a1 a2 a3 a4 := by
  unfold max5; dsimp only; split <;> split <;> split <;> split <;> grind
theorem le_max5_4 (a0 a1 a2 a3 a4 : K) : a4 ≤ max5 a0 a1 a2 a3 a4 := by
  unfold max5; dsimp only; split <;> split <;> split <;> split <;> grind

theorem fin5_elim {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (k : Fin 5) : P k := by
  match k with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4

/-- **Main Theorem 1 (Sharper Single-Index Rank-One KCBS Pentagon Bound in Arbitrary Dimension)**:
    For ANY complex inner product space `H` (finite or infinite dimensional), ANY five unit vectors
    `v : Fin 5 → H` with `⟨v_i, v_{i+1}⟩ = 0` for all `i ∈ Fin 5`, ANY unit vector `ψ ∈ H`,
    and ANY chord index `k : Fin 5` minimizing `z_k = |⟨v_k, v_{k+2}⟩|²`:
      `⟨ψ | ∑_{i=0}^4 P_i | ψ⟩ - 2 ≤ T_{k+2} · T_{k+3}`. -/
theorem kcbs_pentagon_single_index_bound (v : Fin 5 → H) (ψ : H) (k : Fin 5)
    (hunit : ∀ i : Fin 5, hnormSq (K := K) (v i) = 1)
    (hψ : hnormSq (K := K) ψ = 1)
    (horth : ∀ i : Fin 5, hip (K := K) (v i) (v (i + 1)) = 0)
    (hmin : ∀ j : Fin 5, chordOverlap (K := K) v k ≤ chordOverlap (K := K) v j) :
    pentagonExpectation (K := K) v ψ - 2 ≤
    chordOrderScore (K := K) v (k + 2) * chordOrderScore (K := K) v (k + 3) := by
  let u0 := v k; let u1 := v (k + 2); let u2 := v (k + 4); let u3 := v (k + 1); let u4 := v (k + 3)
  have horth_rev : ∀ i : Fin 5, hip (K := K) (v (i + 1)) (v i) = 0 := by
    intro i; rw [hip_conj_symm (K := K) (v i) (v (i + 1)), horth i]; apply Cx.ext <;> simp <;> grind
  have h02 : hip (K := K) u0 u2 = 0 := by
    show hip (K := K) (v k) (v (k + 4)) = 0
    have hk : (k + 4) + 1 = k := fin5_elim (P := fun j : Fin 5 => (j + 4) + 1 = j)
      rfl rfl rfl rfl rfl k
    have h := horth_rev (k + 4)
    rw [hk] at h
    exact h
  have h03 : hip (K := K) u0 u3 = 0 := horth k
  have h13 : hip (K := K) u1 u3 = 0 := by
    show hip (K := K) (v (k + 2)) (v (k + 1)) = 0
    have hk : k + 2 = (k + 1) + 1 := fin5_elim (P := fun j : Fin 5 => j + 2 = (j + 1) + 1)
      rfl rfl rfl rfl rfl k
    rw [hk]; exact horth_rev (k + 1)
  have h14 : hip (K := K) u1 u4 = 0 := by
    show hip (K := K) (v (k + 2)) (v (k + 3)) = 0
    have hk : k + 3 = (k + 2) + 1 := fin5_elim (P := fun j : Fin 5 => j + 3 = (j + 2) + 1)
      rfl rfl rfl rfl rfl k
    rw [hk]; exact horth (k + 2)
  have h24 : hip (K := K) u2 u4 = 0 := by
    show hip (K := K) (v (k + 4)) (v (k + 3)) = 0
    have hk : k + 4 = (k + 3) + 1 := fin5_elim (P := fun j : Fin 5 => j + 4 = (j + 3) + 1)
      rfl rfl rfl rfl rfl k
    rw [hk]; exact horth_rev (k + 3)
  have hz1 : Cx.normSq (hip (K := K) u1 u2) = chordOverlap (K := K) v (k + 2) := by
    unfold chordOverlap
    have hk : (k + 2) + 2 = k + 4 := fin5_elim (P := fun j : Fin 5 => (j + 2) + 2 = j + 4)
      rfl rfl rfl rfl rfl k
    rw [hk]
  have hz4 : Cx.normSq (hip (K := K) u4 u0) = chordOverlap (K := K) v (k + 3) := by
    unfold chordOverlap
    have hk : (k + 3) + 2 = k := fin5_elim (P := fun j : Fin 5 => (j + 3) + 2 = j)
      rfl rfl rfl rfl rfl k
    rw [hk]
  have hstar := kcbs_star_bound (K := K) u0 u1 u2 u3 u4 ψ
    (hunit k) (hunit (k + 2)) (hunit (k + 4)) (hunit (k + 1)) (hunit (k + 3)) hψ
    h02 h03 h13 h14 h24
    (by rw [hz1]; exact hmin (k + 2))
    (by rw [hz4]; exact hmin (k + 3))
  rw [hz1, hz4] at hstar
  have hsum : pentagonExpectation (K := K) v ψ =
      Cx.normSq (hip (K := K) u0 ψ) + Cx.normSq (hip (K := K) u1 ψ) +
      Cx.normSq (hip (K := K) u2 ψ) + Cx.normSq (hip (K := K) u3 ψ) +
      Cx.normSq (hip (K := K) u4 ψ) := by
    exact fin5_elim (P := fun j : Fin 5 =>
      pentagonExpectation (K := K) v ψ =
      Cx.normSq (hip (K := K) (v j) ψ) + Cx.normSq (hip (K := K) (v (j + 2)) ψ) +
      Cx.normSq (hip (K := K) (v (j + 4)) ψ) + Cx.normSq (hip (K := K) (v (j + 1)) ψ) +
      Cx.normSq (hip (K := K) (v (j + 3)) ψ))
      (by unfold pentagonExpectation; grind)
      (by unfold pentagonExpectation; grind)
      (by unfold pentagonExpectation; grind)
      (by unfold pentagonExpectation; grind)
      (by unfold pentagonExpectation; grind) k
  rw [hsum]
  exact hstar

/-- **Main Theorem 2 (Conjecture 2 of Shengjun Wu, arXiv:2611.24604v1, for All Rank-One Projectors
    in Arbitrary Dimension)**:
    For EVERY complex inner product space `H` (of any finite or infinite dimension), EVERY orthogonal
    pentagon of rank-one projectors `P_i = |v_i⟩⟨v_i|` (`i ∈ Fin 5`, `P_i P_{i+1} = 0`), and EVERY
    unit state `ψ ∈ H`:
      `⟨ψ | ∑_{i=0}^4 P_i | ψ⟩ - 2 ≤ max_{i ∈ Fin 5} (T_i · T_{i+1})`,
    where `T_i = √(z_i(1 - z_i)) = ‖[P_i, P_{i+2}]‖_op` (`rank_one_commutator_norm_sq_le` &
    `rank_one_commutator_attained`). -/
theorem wu_conjecture_2_rank_one (v : Fin 5 → H) (ψ : H)
    (hunit : ∀ i : Fin 5, hnormSq (K := K) (v i) = 1)
    (hψ : hnormSq (K := K) ψ = 1)
    (horth : ∀ i : Fin 5, hip (K := K) (v i) (v (i + 1)) = 0) :
    let T := chordOrderScore (K := K) v
    pentagonExpectation (K := K) v ψ - 2 ≤
    max5 (T 0 * T 1) (T 1 * T 2) (T 2 * T 3) (T 3 * T 4) (T 4 * T 0) := by
  intro T
  let z := chordOverlap (K := K) v
  have hex : ∃ k : Fin 5, ∀ j : Fin 5, z k ≤ z j := by
    by_cases h01 : z 0 ≤ z 1
    · by_cases h02 : z 0 ≤ z 2
      · by_cases h03 : z 0 ≤ z 3
        · by_cases h04 : z 0 ≤ z 4
          · exact ⟨0, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
          · exact ⟨4, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
        · by_cases h34 : z 3 ≤ z 4
          · exact ⟨3, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
          · exact ⟨4, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
      · by_cases h23 : z 2 ≤ z 3
        · by_cases h24 : z 2 ≤ z 4
          · exact ⟨2, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
          · exact ⟨4, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
        · by_cases h34 : z 3 ≤ z 4
          · exact ⟨3, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
          · exact ⟨4, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
    · by_cases h12 : z 1 ≤ z 2
      · by_cases h13 : z 1 ≤ z 3
        · by_cases h14 : z 1 ≤ z 4
          · exact ⟨1, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
          · exact ⟨4, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
        · by_cases h34 : z 3 ≤ z 4
          · exact ⟨3, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
          · exact ⟨4, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
      · by_cases h23 : z 2 ≤ z 3
        · by_cases h24 : z 2 ≤ z 4
          · exact ⟨2, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
          · exact ⟨4, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
        · by_cases h34 : z 3 ≤ z 4
          · exact ⟨3, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
          · exact ⟨4, fin5_elim (by grind) (by grind) (by grind) (by grind) (by grind)⟩
  rcases hex with ⟨k, hk⟩
  have hbound := kcbs_pentagon_single_index_bound (K := K) v ψ k hunit hψ horth hk
  have hle_max : T (k + 2) * T (k + 3) ≤
      max5 (T 0 * T 1) (T 1 * T 2) (T 2 * T 3) (T 3 * T 4) (T 4 * T 0) :=
    fin5_elim (P := fun j : Fin 5 =>
      T (j + 2) * T (j + 3) ≤ max5 (T 0 * T 1) (T 1 * T 2) (T 2 * T 3) (T 3 * T 4) (T 4 * T 0))
      (le_max5_2 _ _ _ _ _) (le_max5_3 _ _ _ _ _) (le_max5_4 _ _ _ _ _)
      (le_max5_0 _ _ _ _ _) (le_max5_1 _ _ _ _ _) k
  exact Std.IsPreorder.le_trans _ _ _ hbound hle_max

/-- **Sharpness at the KCBS Optimum**:
    At `z = (3 - √5) / 2`, the order score product `T² = z (1 - z)` equals `√5 - 2`, matching
    the KCBS maximal quantum violation `λ_max - 2 = √5 - 2` with exact equality. -/
theorem kcbs_optimum_equality :
    let s5 : K := RealSqrtField.sqrt 5
    let z : K := (3 - s5) / 2
    let T : K := RealSqrtField.sqrt (z * (1 - z))
    T * T = s5 - 2 := by
  intro s5 z T
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hs5_sq : s5 * s5 = 5 := RealSqrtField.sq_sqrt (by grind)
  have hs5_gt2 : 2 < s5 := by
    have h4lt5 : (2 : K) * 2 < s5 * s5 := by grind
    have hnn := RealSqrtField.sqrt_nonneg (5 : K)
    by_cases hle : s5 ≤ 2
    · have := mul_le_mul_of_nonneg hle hle hnn (by grind); grind
    · grind
  have h2ne : (2 : K) ≠ 0 := by grind
  have h2inv := Field.mul_inv_cancel h2ne
  have hz_eq : z * (1 - z) = s5 - 2 := by
    show ((3 - s5) / 2) * (1 - (3 - s5) / 2) = s5 - 2
    rw [Field.div_eq_mul_inv]
    grind
  rw [RealSqrtField.sq_sqrt (by rw [hz_eq]; grind), hz_eq]

end MainTheorems

/-! ## Section 6: Explicit 3D KCBS Pentagon Witness & Machine-Verified Sharpness -/

section KCBSWitness

variable {K : Type} [RealSqrtField K]

/-- Concrete 3-dimensional complex inner product space `(Cx K)³` (modeling `ℂ³`). -/
structure Vec3 (K : Type) where
  x : Cx K
  y : Cx K
  z : Cx K

instance : ComplexInnerSpace K (Vec3 K) where
  zero := ⟨0, 0, 0⟩
  add a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
  smul c a := ⟨c * a.x, c * a.y, c * a.z⟩
  ip a b := Cx.conj a.x * b.x + Cx.conj a.y * b.y + Cx.conj a.z * b.z
  ip_conj_symm a b := by
    apply Cx.ext <;> simp <;> grind
  ip_add_right a b c := by
    apply Cx.ext <;> simp <;> grind
  ip_smul_right c a b := by
    apply Cx.ext <;> simp <;> grind
  ip_self_nonneg a := by
    have h1 := Cx.normSq_nonneg a.x
    have h2 := Cx.normSq_nonneg a.y
    have h3 := Cx.normSq_nonneg a.z
    simp [Cx.normSq_def] at h1 h2 h3 ⊢
    grind
  ip_self_im a := by
    simp; grind

/-- Real-coordinate vector `(a, b, c) ∈ K³ ⊂ (Cx K)³`. -/
def realVec3 (a b c : K) : Vec3 K := ⟨Cx.ofReal a, Cx.ofReal b, Cx.ofReal c⟩

theorem hip_realVec3 (a1 b1 c1 a2 b2 c2 : K) :
    hip (K := K) (realVec3 a1 b1 c1) (realVec3 a2 b2 c2) =
    Cx.ofReal (a1 * a2 + b1 * b2 + c1 * c2) := by
  apply Cx.ext
  · show (Cx.conj (Cx.ofReal a1) * Cx.ofReal a2 + Cx.conj (Cx.ofReal b1) * Cx.ofReal b2 +
          Cx.conj (Cx.ofReal c1) * Cx.ofReal c2).re = a1 * a2 + b1 * b2 + c1 * c2
    simp; grind
  · show (Cx.conj (Cx.ofReal a1) * Cx.ofReal a2 + Cx.conj (Cx.ofReal b1) * Cx.ofReal b2 +
          Cx.conj (Cx.ofReal c1) * Cx.ofReal c2).im = 0
    simp; grind

/-- Algebraic coordinates of the standard real 3D KCBS pentagon (`azimuths 4πj/5`,
    common height `h = 5^{-1/4}`, radius `r = √(1 - 1/√5)`). -/
noncomputable def kcbsVec (i : Fin 5) : Vec3 K :=
  let s5 : K := RealSqrtField.sqrt 5
  let cz : K := RealSqrtField.sqrt (1 / s5)
  let r : K := RealSqrtField.sqrt (1 - 1 / s5)
  let c1 : K := -(1 + s5) / 4
  let s1 : K := RealSqrtField.sqrt ((5 - s5) / 8)
  let c2 : K := (s5 - 1) / 4
  let s2 : K := RealSqrtField.sqrt ((5 + s5) / 8)
  match i with
  | ⟨0, _⟩ => realVec3 r 0 cz
  | ⟨1, _⟩ => realVec3 (r * c1) (r * s1) cz
  | ⟨2, _⟩ => realVec3 (r * c2) (-(r * s2)) cz
  | ⟨3, _⟩ => realVec3 (r * c2) (r * s2) cz
  | ⟨4, _⟩ => realVec3 (r * c1) (-(r * s1)) cz

/-- Unit state `ψ = (0, 0, 1) ∈ (Cx K)³` attaining the maximal KCBS value `√5`. -/
def kcbsPsi : Vec3 K := realVec3 0 0 1

/-- **Formal Sharpness Witness (`wu_conjecture_2_rank_one_sharp`)**:
    In the explicit 3D complex inner product space `Vec3 K` (instantiating to `ℂ³`), the five
    explicit real unit vectors `kcbsVec 0, ..., kcbsVec 4` form an orthogonal pentagon with
    unit state `kcbsPsi = e₃` attaining exact equality in both `kcbs_pentagon_single_index_bound`
    and `wu_conjecture_2_rank_one`, with both sides equal to `√5 - 2`. -/
theorem wu_conjecture_2_rank_one_sharp :
    let v : Fin 5 → Vec3 K := kcbsVec (K := K)
    let ψ : Vec3 K := kcbsPsi (K := K)
    (∀ i : Fin 5, hnormSq (K := K) (v i) = 1) ∧
    hnormSq (K := K) ψ = 1 ∧
    (∀ i : Fin 5, hip (K := K) (v i) (v (i + 1)) = 0) ∧
    pentagonExpectation (K := K) v ψ - 2 = RealSqrtField.sqrt 5 - 2 ∧
    (let T := chordOrderScore (K := K) v
     pentagonExpectation (K := K) v ψ - 2 =
       max5 (T 0 * T 1) (T 1 * T 2) (T 2 * T 3) (T 3 * T 4) (T 4 * T 0)) := by
  intro v ψ
  let s5 : K := RealSqrtField.sqrt 5
  let cz : K := RealSqrtField.sqrt (1 / s5)
  let r : K := RealSqrtField.sqrt (1 - 1 / s5)
  let c1 : K := -(1 + s5) / 4
  let s1 : K := RealSqrtField.sqrt ((5 - s5) / 8)
  let c2 : K := (s5 - 1) / 4
  let s2 : K := RealSqrtField.sqrt ((5 + s5) / 8)
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hs5_sq : s5 * s5 = 5 := RealSqrtField.sq_sqrt (by grind)
  have hs5_nn : 0 ≤ s5 := RealSqrtField.sqrt_nonneg 5
  have hs5_gt2 : 2 < s5 := by
    by_cases hle : s5 ≤ 2
    · have := mul_le_mul_of_nonneg hle hle hs5_nn (by grind); grind
    · grind
  have hs5_lt3 : s5 < 3 := by
    by_cases hge : 3 ≤ s5
    · have := mul_le_mul_of_nonneg hge hge (by grind) hs5_nn; grind
    · grind
  have hs5_ne : s5 ≠ 0 := by grind
  have hs5_inv : s5 * s5⁻¹ = 1 := Field.mul_inv_cancel hs5_ne
  have h4_ne : (4 : K) ≠ 0 := by grind
  have h4_inv : (4 : K) * (4 : K)⁻¹ = 1 := Field.mul_inv_cancel h4_ne
  have h8_ne : (8 : K) ≠ 0 := by grind
  have h8_inv : (8 : K) * (8 : K)⁻¹ = 1 := Field.mul_inv_cancel h8_ne
  have h2_ne : (2 : K) ≠ 0 := by grind
  have h2_inv : (2 : K) * (2 : K)⁻¹ = 1 := Field.mul_inv_cancel h2_ne
  have h1s5_pos : 0 < 1 / s5 := div_pos_of_pos h01 (by grind)
  have h1s5_lt1 : 1 / s5 < 1 := by
    rw [Field.div_eq_mul_inv]
    by_cases hge : 1 ≤ 1 * s5⁻¹
    · have := mul_le_mul_of_nonneg_left hge (show 0 ≤ s5 by grind); grind
    · grind
  have hcz_sq : cz * cz = 1 / s5 := RealSqrtField.sq_sqrt (by grind)
  have hr_sq : r * r = 1 - 1 / s5 := RealSqrtField.sq_sqrt (by grind)
  have hs1_sq : s1 * s1 = (5 - s5) / 8 :=
    RealSqrtField.sq_sqrt (div_nonneg_of_nonneg_pos (by grind) (by grind))
  have hs2_sq : s2 * s2 = (5 + s5) / 8 :=
    RealSqrtField.sq_sqrt (div_nonneg_of_nonneg_pos (by grind) (by grind))
  have hs1s2 : s1 * s2 = s5 / 4 := by
    have hnn1 : 0 ≤ s1 * s2 := mul_nonneg (RealSqrtField.sqrt_nonneg _) (RealSqrtField.sqrt_nonneg _)
    have hnn2 : 0 ≤ s5 / 4 := div_nonneg_of_nonneg_pos hs5_nn (by grind)
    have hsq : (s1 * s2) * (s1 * s2) = (s5 / 4) * (s5 / 4) := by
      have hl : (s1 * s2) * (s1 * s2) = (s1 * s1) * (s2 * s2) := by grind
      rw [hl, hs1_sq, hs2_sq, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      grind
    exact le_antisymm (le_of_sq_le_sq hnn2 (by grind)) (le_of_sq_le_sq hnn1 (by grind))
  have hc1_s1 : c1 * c1 + s1 * s1 = 1 := by
    rw [hs1_sq]; show (-(1 + s5) / 4) * (-(1 + s5) / 4) + (5 - s5) / 8 = 1
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hc2_s2 : c2 * c2 + s2 * s2 = 1 := by
    rw [hs2_sq]; show ((s5 - 1) / 4) * ((s5 - 1) / 4) + (5 + s5) / 8 = 1
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have horth_alg : r * r * c1 + cz * cz = 0 := by
    rw [hr_sq, hcz_sq]; show (1 - 1 / s5) * (-(1 + s5) / 4) + 1 / s5 = 0
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hc1c2_sub : c1 * c2 - s1 * s2 = c1 := by
    rw [hs1s2]; show (-(1 + s5) / 4) * ((s5 - 1) / 4) - s5 / 4 = -(1 + s5) / 4
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hc2_sub_s2 : c2 * c2 - s2 * s2 = c1 := by
    rw [hs2_sq]; show ((s5 - 1) / 4) * ((s5 - 1) / 4) - (5 + s5) / 8 = -(1 + s5) / 4
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hc1c2_add : c1 * c2 + s1 * s2 = c2 := by
    rw [hs1s2]; show (-(1 + s5) / 4) * ((s5 - 1) / 4) + s5 / 4 = (s5 - 1) / 4
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hc1_sub_s1 : c1 * c1 - s1 * s1 = c2 := by
    rw [hs1_sq]; show (-(1 + s5) / 4) * (-(1 + s5) / 4) - (5 - s5) / 8 = (s5 - 1) / 4
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hchord_val : r * r * c2 + cz * cz = (s5 - 1) / 2 := by
    rw [hr_sq, hcz_sq]; show (1 - 1 / s5) * ((s5 - 1) / 4) + 1 / s5 = (s5 - 1) / 2
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
  have hchord_sq : ((s5 - 1) / 2) * ((s5 - 1) / 2) = (3 - s5) / 2 := by
    simp only [Field.div_eq_mul_inv]
    have hnum : (s5 - 1) * (s5 - 1) = 2 * (3 - s5) := by grind
    calc ((s5 - 1) * 2⁻¹) * ((s5 - 1) * 2⁻¹)
        = ((s5 - 1) * (s5 - 1)) * 2⁻¹ * 2⁻¹ := by grind
      _ = (2 * (3 - s5)) * 2⁻¹ * 2⁻¹ := by rw [hnum]
      _ = (3 - s5) * (2 * 2⁻¹) * 2⁻¹ := by grind
      _ = (3 - s5) * 2⁻¹ := by rw [h2_inv]; grind
  -- 1. All five vectors have unit norm:
  have hunit : ∀ i : Fin 5, hnormSq (K := K) (v i) = 1 :=
    fin5_elim
      (by unfold hnormSq; change (hip (K := K) (realVec3 r 0 cz) (realVec3 r 0 cz)).re = 1; rw [hip_realVec3]; simp; grind)
      (by
        unfold hnormSq
        change (hip (K := K) (realVec3 (r * c1) (r * s1) cz) (realVec3 (r * c1) (r * s1) cz)).re = 1
        rw [hip_realVec3]; simp
        have hfac : r * c1 * (r * c1) + r * s1 * (r * s1) + cz * cz = r * r * (c1 * c1 + s1 * s1) + cz * cz := by grind
        rw [hfac, hc1_s1, hr_sq, hcz_sq]; grind)
      (by
        unfold hnormSq
        change (hip (K := K) (realVec3 (r * c2) (-(r * s2)) cz) (realVec3 (r * c2) (-(r * s2)) cz)).re = 1
        rw [hip_realVec3]; simp
        have hfac : r * c2 * (r * c2) + -(r * s2) * -(r * s2) + cz * cz = r * r * (c2 * c2 + s2 * s2) + cz * cz := by grind
        rw [hfac, hc2_s2, hr_sq, hcz_sq]; grind)
      (by
        unfold hnormSq
        change (hip (K := K) (realVec3 (r * c2) (r * s2) cz) (realVec3 (r * c2) (r * s2) cz)).re = 1
        rw [hip_realVec3]; simp
        have hfac : r * c2 * (r * c2) + r * s2 * (r * s2) + cz * cz = r * r * (c2 * c2 + s2 * s2) + cz * cz := by grind
        rw [hfac, hc2_s2, hr_sq, hcz_sq]; grind)
      (by
        unfold hnormSq
        change (hip (K := K) (realVec3 (r * c1) (-(r * s1)) cz) (realVec3 (r * c1) (-(r * s1)) cz)).re = 1
        rw [hip_realVec3]; simp
        have hfac : r * c1 * (r * c1) + -(r * s1) * -(r * s1) + cz * cz = r * r * (c1 * c1 + s1 * s1) + cz * cz := by grind
        rw [hfac, hc1_s1, hr_sq, hcz_sq]; grind)
  -- 2. State `ψ = e₃` has unit norm:
  have hψ : hnormSq (K := K) ψ = 1 := by
    unfold hnormSq; change (hip (K := K) (realVec3 (0 : K) 0 1) (realVec3 0 0 1)).re = 1
    rw [hip_realVec3]; simp; grind
  -- 3. Adjacent pentagon vectors are orthogonal (`⟨v_i, v_{i+1}⟩ = 0`):
  have horth : ∀ i : Fin 5, hip (K := K) (v i) (v (i + 1)) = 0 :=
    fin5_elim
      (by change hip (K := K) (realVec3 r 0 cz) (realVec3 (r * c1) (r * s1) cz) = 0; rw [hip_realVec3]; apply Cx.ext <;> simp <;> grind)
      (by
        change hip (K := K) (realVec3 (r * c1) (r * s1) cz) (realVec3 (r * c2) (-(r * s2)) cz) = 0
        rw [hip_realVec3]; apply Cx.ext
        · simp
          have hfac : r * c1 * (r * c2) + r * s1 * -(r * s2) + cz * cz = r * r * (c1 * c2 - s1 * s2) + cz * cz := by grind
          rw [hfac, hc1c2_sub, horth_alg]
        · simp)
      (by
        change hip (K := K) (realVec3 (r * c2) (-(r * s2)) cz) (realVec3 (r * c2) (r * s2) cz) = 0
        rw [hip_realVec3]; apply Cx.ext
        · simp
          have hfac : r * c2 * (r * c2) + -(r * s2) * (r * s2) + cz * cz = r * r * (c2 * c2 - s2 * s2) + cz * cz := by grind
          rw [hfac, hc2_sub_s2, horth_alg]
        · simp)
      (by
        change hip (K := K) (realVec3 (r * c2) (r * s2) cz) (realVec3 (r * c1) (-(r * s1)) cz) = 0
        rw [hip_realVec3]; apply Cx.ext
        · simp
          have hfac : r * c2 * (r * c1) + r * s2 * -(r * s1) + cz * cz = r * r * (c1 * c2 - s1 * s2) + cz * cz := by grind
          rw [hfac, hc1c2_sub, horth_alg]
        · simp)
      (by change hip (K := K) (realVec3 (r * c1) (-(r * s1)) cz) (realVec3 r 0 cz) = 0; rw [hip_realVec3]; apply Cx.ext <;> simp <;> grind)
  -- 4. Expectation at `ψ = e₃`: each `|⟨v_i, ψ⟩|² = cz² = 1 / √5`, summing to `5 / √5 = √5`!
  have hip_ψ : ∀ i : Fin 5, Cx.normSq (hip (K := K) (v i) ψ) = 1 / s5 :=
    fin5_elim
      (by change Cx.normSq (hip (K := K) (realVec3 r 0 cz) (realVec3 0 0 1)) = 1 / s5; rw [hip_realVec3]; simp; grind)
      (by change Cx.normSq (hip (K := K) (realVec3 (r * c1) (r * s1) cz) (realVec3 0 0 1)) = 1 / s5; rw [hip_realVec3]; simp; grind)
      (by change Cx.normSq (hip (K := K) (realVec3 (r * c2) (-(r * s2)) cz) (realVec3 0 0 1)) = 1 / s5; rw [hip_realVec3]; simp; grind)
      (by change Cx.normSq (hip (K := K) (realVec3 (r * c2) (r * s2) cz) (realVec3 0 0 1)) = 1 / s5; rw [hip_realVec3]; simp; grind)
      (by change Cx.normSq (hip (K := K) (realVec3 (r * c1) (-(r * s1)) cz) (realVec3 0 0 1)) = 1 / s5; rw [hip_realVec3]; simp; grind)
  have hexp_val : pentagonExpectation (K := K) v ψ - 2 = s5 - 2 := by
    unfold pentagonExpectation
    rw [hip_ψ 0, hip_ψ 1, hip_ψ 2, hip_ψ 3, hip_ψ 4, Field.div_eq_mul_inv]
    grind
  -- 5. All five chord overlaps equal `(3 - √5) / 2`, so every `T_i * T_{i+1} = √5 - 2`!
  have hchord : ∀ i : Fin 5, chordOverlap (K := K) v i = (3 - s5) / 2 :=
    fin5_elim
      (by unfold chordOverlap; change Cx.normSq (hip (K := K) (realVec3 r 0 cz) (realVec3 (r * c2) (-(r * s2)) cz)) = _; rw [hip_realVec3]; simp; grind)
      (by unfold chordOverlap; change Cx.normSq (hip (K := K) (realVec3 (r * c1) (r * s1) cz) (realVec3 (r * c2) (r * s2) cz)) = _; rw [hip_realVec3]; simp; grind)
      (by unfold chordOverlap; change Cx.normSq (hip (K := K) (realVec3 (r * c2) (-(r * s2)) cz) (realVec3 (r * c1) (-(r * s1)) cz)) = _; rw [hip_realVec3]; simp; grind)
      (by unfold chordOverlap; change Cx.normSq (hip (K := K) (realVec3 (r * c2) (r * s2) cz) (realVec3 r 0 cz)) = _; rw [hip_realVec3]; simp; grind)
      (by unfold chordOverlap; change Cx.normSq (hip (K := K) (realVec3 (r * c1) (-(r * s1)) cz) (realVec3 (r * c1) (r * s1) cz)) = _; rw [hip_realVec3]; simp; grind)
  have hT_eq : ∀ i : Fin 5, chordOrderScore (K := K) v i =
      RealSqrtField.sqrt (((3 - s5) / 2) * (1 - (3 - s5) / 2)) := by
    intro i; unfold chordOrderScore; rw [hchord i]
  have hTT : ∀ i j : Fin 5, chordOrderScore (K := K) v i * chordOrderScore (K := K) v j = s5 - 2 := by
    intro i j; rw [hT_eq i, hT_eq j]; exact kcbs_optimum_equality
  have hmax_eq :
      max5 (chordOrderScore (K := K) v 0 * chordOrderScore (K := K) v 1)
           (chordOrderScore (K := K) v 1 * chordOrderScore (K := K) v 2)
           (chordOrderScore (K := K) v 2 * chordOrderScore (K := K) v 3)
           (chordOrderScore (K := K) v 3 * chordOrderScore (K := K) v 4)
           (chordOrderScore (K := K) v 4 * chordOrderScore (K := K) v 0) = s5 - 2 := by
    rw [hTT 0 1, hTT 1 2, hTT 2 3, hTT 3 4, hTT 4 0]
    unfold max5
    simp
  refine ⟨hunit, hψ, horth, hexp_val, ?_⟩
  dsimp only
  rw [hexp_val, hmax_eq]

end KCBSWitness

end PentagonKCBS

#print axioms PentagonKCBS.rank_one_commutator_norm_sq_le
#print axioms PentagonKCBS.rank_one_commutator_attained
#print axioms PentagonKCBS.kcbs_pentagon_single_index_bound
#print axioms PentagonKCBS.wu_conjecture_2_rank_one
#print axioms PentagonKCBS.kcbs_optimum_equality
#print axioms PentagonKCBS.wu_conjecture_2_rank_one_sharp

