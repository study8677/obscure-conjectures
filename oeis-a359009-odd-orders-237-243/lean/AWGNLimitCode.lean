import AWGNLimitAlgebra

namespace AwgnSphere

open AwgnCompletion
open AwgnBisection (StrictSteps strict_steps_ge_id)
open AwgnFieldProjection (dot)

local notation "R" => RatCompletion

def TendsPositiveInfinity (t : Nat→R) : Prop :=
  ∀ A:R, ∃ N, ∀ n, N≤n → A≤t n

theorem tendsInfinity_subseq (t : Nat→R) (s : Nat→Nat) (h : StrictSteps s)
    (ht : TendsPositiveInfinity t) : TendsPositiveInfinity (fun n=>t (s n)) := by
  intro A
  obtain ⟨N,H⟩ := ht A
  exact ⟨N,fun n hn=>H (s n) (Nat.le_trans hn (strict_steps_ge_id s h n))⟩

theorem scaled_upper_limit_nonpositive (t x : Nat→R) (a C : R)
    (hC : 0≤C) (ht : TendsPositiveInfinity t) (hx : RealConverges x a)
    (h : ∃ N, ∀ n, N≤n → t n*x n≤C) : a≤0 := by
  apply limit_le_of_eventual_epsilon x a hx
  intro ε he
  obtain ⟨A,HA⟩ := ht ((C+1)/ε)
  obtain ⟨B,HB⟩ := h
  refine ⟨max A B,?_⟩
  intro n hn
  have ht' := HA n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hx' := HB n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hε := AwgnFieldToolkit.mul_le_mul_of_nonneg_right ht' (AwgnFieldToolkit.le_of_lt he)
  rw [AwgnFieldToolkit.div_mul_cancel (by grind)] at hε
  have tpos : 0<t n := by
    by_cases hp : 0<t n
    · exact hp
    have hneg : t n≤0 := by grind
    have hmul := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hneg (AwgnFieldToolkit.le_of_lt he)
    rw [AwgnFieldToolkit.zero_mul] at hmul
    grind
  by_cases hxε : x n ≤ ε
  · exact hxε
  have hyp : ε<x n := by grind
  have hlt := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hyp tpos
  grind

theorem converging_unit_code_limit {m d : Nat} (x : Nat→Fin m→Fin d→R)
    (y : Fin m→Fin d→R) (t : Nat→R) (C : R)
    (hC : 0≤C)
    (hu : ∀ n i, dot (x n i) (x n i)=1)
    (hc : ∀ i j, RealConverges (fun n=>x n i j) (y i j))
    (ht : TendsPositiveInfinity t)
    (hpair : ∀ i j, i≠j → ∃ N, ∀ n, N≤n → t n*dot (x n i) (x n j)≤C) :
    (∀ i, dot (y i) (y i)=1) ∧ (∀ i j, i≠j → dot (y i) (y j)≤0) := by
  constructor
  · intro i
    have hdot := limit_dot (fun n=>x n i) (fun n=>x n i) (y i) (y i) (hc i) (hc i)
    have hconst : (fun n=>dot (x n i) (x n i)) = fun _=>1 :=
      funext (fun n=>hu n i)
    rw [hconst] at hdot
    exact limit_unique _ _ 1 hdot (limit_const 1)
  · intro i j ne
    have hdot := limit_dot (fun n=>x n i) (fun n=>x n j) (y i) (y j) (hc i) (hc j)
    exact scaled_upper_limit_nonpositive _ _ _ C hC ht hdot (hpair i j ne)

theorem bounded_scaled_unit_code_subsequence {m d : Nat} (x : Nat→Fin m→Fin d→R)
    (t : Nat→R) (C : R) (hC : 0≤C)
    (hu : ∀ n i, dot (x n i) (x n i)=1) (ht : TendsPositiveInfinity t)
    (hpair : ∀ i j, i≠j → ∃ N, ∀ n, N≤n → t n*dot (x n i) (x n j)≤C) :
    ∃ s : Nat→Nat, StrictSteps s ∧ ∃ y : Fin m→Fin d→R,
      (∀ i j, RealConverges (fun n=>x (s n) i j) (y i j)) ∧
      (∀ i, dot (y i) (y i)=1) ∧ (∀ i j, i≠j → dot (y i) (y j)≤0) := by
  obtain ⟨s,hs,y,hy⟩ := unit_sphere_code_subsequence x hu
  refine ⟨s,hs,y,hy,?_⟩
  apply converging_unit_code_limit (fun n=>x (s n)) y (fun n=>t (s n)) C hC
    (fun n i=>hu (s n) i) hy (tendsInfinity_subseq t s hs ht)
  intro i j ne
  obtain ⟨N,H⟩ := hpair i j ne
  exact ⟨N,fun n hn=>H (s n) (Nat.le_trans hn (strict_steps_ge_id s hs n))⟩

end AwgnSphere

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
