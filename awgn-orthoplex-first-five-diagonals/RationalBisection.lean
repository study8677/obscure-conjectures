import Lean

namespace AwgnBisection

def Cofinal (x : Nat → Rat) (a b : Rat) : Prop :=
  ∀ N : Nat, ∃ j : Nat, N ≤ j ∧ a ≤ x j ∧ x j ≤ b

structure Box (x : Nat → Rat) where
  lo : Rat
  hi : Rat
  ordered : lo ≤ hi
  cofinal : Cofinal x lo hi

def Box.width {x : Nat → Rat} (B : Box x) : Rat := B.hi-B.lo

def midpoint (a b : Rat) : Rat := (a+b)/2

theorem midpoint_bounds (a b : Rat) (h : a ≤ b) :
    a ≤ midpoint a b ∧ midpoint a b ≤ b := by
  unfold midpoint
  grind

theorem right_cofinal_of_not_left (x : Nat → Rat) (a b : Rat)
    (h : Cofinal x a b) (hL : ¬ Cofinal x a (midpoint a b)) :
    Cofinal x (midpoint a b) b := by
  unfold Cofinal at hL
  obtain ⟨N,hN⟩ := Classical.not_forall.mp hL
  intro n
  obtain ⟨j,hj,ha,hb⟩ := h (max N n)
  have hjN : N ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
  have hjn : n ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
  refine ⟨j,hjn,?_,hb⟩
  have he : ¬ x j ≤ midpoint a b := fun H => hN ⟨j,hjN,ha,H⟩
  grind

noncomputable def bisect {x : Nat → Rat} (B : Box x) : Box x := by
  classical
  exact if h : Cofinal x B.lo (midpoint B.lo B.hi) then
    ⟨B.lo,midpoint B.lo B.hi,(midpoint_bounds _ _ B.ordered).1,h⟩
  else
    ⟨midpoint B.lo B.hi,B.hi,(midpoint_bounds _ _ B.ordered).2,
      right_cofinal_of_not_left x B.lo B.hi B.cofinal h⟩

theorem contains_bisect {x : Nat → Rat} (B : Box x) :
    B.lo ≤ (bisect B).lo ∧ (bisect B).hi ≤ B.hi := by
  unfold bisect
  have hh := midpoint_bounds B.lo B.hi B.ordered
  split <;> simp <;> grind

theorem width_bisect {x : Nat → Rat} (B : Box x) :
    (bisect B).width = B.width/2 := by
  unfold bisect Box.width midpoint
  split <;> simp <;> grind

noncomputable def chain {x : Nat → Rat} (B : Box x) : Nat → Box x
  | 0 => B
  | n+1 => bisect (chain B n)

theorem chain_contains {x : Nat → Rat} (B : Box x) (m n : Nat) (H : m ≤ n) :
    (chain B m).lo ≤ (chain B n).lo ∧ (chain B n).hi ≤ (chain B m).hi := by
  induction H with
  | refl => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | @step q _ ih =>
    have step := contains_bisect (chain B q)
    simp only [chain] at *
    exact ⟨Rat.le_trans ih.1 step.1,Rat.le_trans step.2 ih.2⟩

def dyadicWidth (start : Rat) : Nat → Rat
  | 0 => start
  | n+1 => dyadicWidth start n / 2

theorem chain_width {x : Nat → Rat} (B : Box x) (n : Nat) :
    (chain B n).width=dyadicWidth B.width n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [chain, dyadicWidth, width_bisect, ih]

noncomputable def pick {x : Nat → Rat} (B : Box x) : Nat → Nat
  | 0 => Classical.choose ((chain B 0).cofinal 0)
  | n+1 => Classical.choose ((chain B (n+1)).cofinal (pick B n+1))

theorem pick_mem {x : Nat → Rat} (B : Box x) (n : Nat) :
    (chain B n).lo ≤ x (pick B n) ∧ x (pick B n) ≤ (chain B n).hi := by
  cases n with
  | zero => exact (Classical.choose_spec ((chain B 0).cofinal 0)).2
  | succ n => exact (Classical.choose_spec ((chain B (n+1)).cofinal (pick B n+1))).2

theorem pick_strict_step {x : Nat → Rat} (B : Box x) (n : Nat) :
    pick B n < pick B (n+1) := by
  exact (Classical.choose_spec ((chain B (n+1)).cofinal (pick B n+1))).1

theorem bisection_cauchy_modulus {x : Nat → Rat} (B : Box x) (m a b : Nat)
    (ha : m ≤ a) (hb : m ≤ b) :
    x (pick B a) - x (pick B b) ≤ dyadicWidth B.width m := by
  have Ha := pick_mem B a
  have Hb := pick_mem B b
  have Hma := chain_contains B m a ha
  have Hmb := chain_contains B m b hb
  have Hx : x (pick B a) ≤ (chain B m).hi := Rat.le_trans Ha.2 Hma.2
  have Hy : (chain B m).lo ≤ x (pick B b) := Rat.le_trans Hmb.1 Hb.1
  rw [← chain_width B m]
  unfold Box.width
  grind

def StrictSteps (s : Nat → Nat) : Prop := ∀ n, s n < s (n+1)

theorem strict_steps_mono (s : Nat → Nat) (h : StrictSteps s) (a b : Nat)
    (hab : a ≤ b) : s a ≤ s b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step q _ ih => exact Nat.le_trans ih (Nat.le_of_lt (h q))

theorem strict_steps_ge_id (s : Nat → Nat) (h : StrictSteps s) (n : Nat) : n ≤ s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn := h n
    omega

theorem finite_rational_cube_subsequence {d : Nat} (x : Nat → Fin d → Rat)
    (h : ∀ n i, -1 ≤ x n i ∧ x n i ≤ 1) :
    ∃ s : Nat → Nat, StrictSteps s ∧
      ∀ m a b : Nat, m ≤ a → m ≤ b → ∀ i,
        x (s a) i - x (s b) i ≤ dyadicWidth 2 m := by
  induction d with
  | zero =>
    refine ⟨id,fun q => Nat.lt_succ_self q,?_⟩
    intro _ _ _ _ _ i
    exact Fin.elim0 i
  | succ d ih =>
    let u : Nat → Rat := fun n => x n 0
    let B : Box u := ⟨-1, 1, by grind, fun n => ⟨n, Nat.le_refl n, h n 0⟩⟩
    let a : Nat → Nat := pick B
    have ha : StrictSteps a := pick_strict_step B
    let y : Nat → Fin d → Rat := fun n i => x (a n) i.succ
    obtain ⟨b,hb,H⟩ := ih y (fun n i => h (a n) i.succ)
    refine ⟨fun n => a (b n),?_,?_⟩
    · intro n
      have h0 := hb n
      have h1 := strict_steps_mono a ha (b n+1) (b (n+1)) (by omega)
      have h2 := ha (b n)
      exact Nat.lt_of_lt_of_le h2 h1
    · intro m p q hp hq i
      refine Fin.cases ?_ (fun j => ?_) i
      · have bp := strict_steps_ge_id b hb p
        have bq := strict_steps_ge_id b hb q
        have H0 := bisection_cauchy_modulus B m (b p) (b q) (by omega) (by omega)
        have W : B.width=2 := by simp [B,Box.width] <;> grind
        rwa [W] at H0
      · exact H m p q hp hq j

theorem dyadic_times_power (w : Rat) (n : Nat) :
    dyadicWidth w n * (2 : Rat)^n=w := by
  induction n with
  | zero => simp [dyadicWidth, Rat.pow_zero] <;> grind
  | succ n ih =>
    simp only [dyadicWidth,Rat.pow_succ]
    calc
      dyadicWidth w n / 2 * ((2 : Rat)^n * 2) =
          (dyadicWidth w n / 2 * 2) * (2 : Rat)^n := by grind
      _ = w := by rw [Rat.div_mul_cancel (by decide),ih]

theorem nat_le_power_two (n : Nat) : (n : Rat)+1 ≤ (2 : Rat)^n := by
  induction n with
  | zero => simp [Rat.pow_zero] <;> grind
  | succ n ih =>
    rw [Rat.pow_succ]
    have hn : 0 ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
    have hh := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ (2 : Rat) by decide)
    have he : ((n + 1 : Nat) : Rat) = (n : Rat)+1 := by simp
    change ((n+1 : Nat) : Rat)+1 ≤ _
    rw [he]
    grind

theorem rat_has_nat_upper (q : Rat) : ∃ n : Nat, q < (n : Rat) := by
  by_cases h : 0 ≤ q
  · let i := q.floor + 1
    have hi : q < (i : Rat) := Rat.lt_floor_add_one q
    have hpos : 0 < (i : Rat) := by grind
    have hi' : 0 < i := by exact_mod_cast hpos
    have e : (i.toNat : Int)=i := Int.toNat_of_nonneg (by omega)
    refine ⟨i.toNat,?_⟩
    have ei : (i.toNat : Rat) = (i : Rat) := by exact_mod_cast e
    rw [ei]
    exact hi
  · refine ⟨0,?_⟩
    change q < 0
    grind

theorem dyadic_eventually_small (w ε : Rat) (hε : 0 < ε) :
    ∃ n, dyadicWidth w n < ε := by
  obtain ⟨n, h⟩ := rat_has_nat_upper (w/ε)
  have hlo := (Rat.div_lt_iff hε).mp h
  have hk : (n : Rat) ≤ (2 : Rat)^n := by
    have H := nat_le_power_two n
    grind
  have hm := Rat.mul_le_mul_of_nonneg_right hk (Rat.le_of_lt hε)
  have hbig : w < ε * (2 : Rat)^n := by
    rw [Rat.mul_comm ε ((2 : Rat)^n)]
    grind
  have hn : 0 < (2 : Rat)^n := Rat.pow_pos (by decide)
  refine ⟨n,?_⟩
  by_cases h : dyadicWidth w n < ε
  · exact h
  have hab : ε ≤ dyadicWidth w n := by grind
  have ha := Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt hn)
  rw [dyadic_times_power] at ha
  grind

def RationalCauchy {d : Nat} (x : Nat → Fin d → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ a b : Nat, N ≤ a → N ≤ b → ∀ i,
    x a i - x b i < ε

theorem finite_rational_cube_cauchy {d : Nat} (x : Nat → Fin d → Rat)
    (h : ∀ n i, -1 ≤ x n i ∧ x n i ≤ 1) :
    ∃ s : Nat → Nat, StrictSteps s ∧ RationalCauchy (fun n => x (s n)) := by
  obtain ⟨s, hs, hu⟩ := finite_rational_cube_subsequence x h
  refine ⟨s,hs,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := dyadic_eventually_small 2 ε hε
  refine ⟨N,?_⟩
  intro a b ha hb i
  have H := hu N a b ha hb i
  grind

end AwgnBisection

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError "unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
