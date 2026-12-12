import Lean
import ConjugateResidues
import TreeReduction

namespace A238822Even.ResidueLift

open A401089.TreeReduction

def Stable (m step : Nat) (xs : List Nat) : Prop :=
  ∀ j, j<m → xs.count j=xs.count ((j+step)%m)

theorem lift_div {q t j : Nat} (hq : 0<q) (ht : t<q) :
    (t+q*j)/q=j := by rw [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt ht,Nat.zero_add]

theorem lift_mod {q t j : Nat} (ht : t<q) :
    (t+q*j)%q=t := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]

theorem count_normalized {q t j : Nat} (hq : 0<q) (ht : t<q) (xs : List Nat) :
    (normalizedTerms q t xs).count j=xs.count (t+q*j) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x%q=t
    · have e : x/q=j ↔ x=t+q*j := by
        constructor
        · intro e
          have := Nat.mod_add_div x q
          rw [h,e] at this
          exact this.symm
        · intro e
          rw [e,lift_div hq ht]
      simp [normalizedTerms,h,List.count_cons,beq_iff_eq,ih,e]
    · have ne : x≠t+q*j := fun e=>h (e.symm ▸ lift_mod ht)
      simp [normalizedTerms,h,ih,ne]

theorem residue_lift_shift {q m t j s : Nat} (_hq : 0<q) (hm : 0<m) (ht : t<q) :
    (t+q*j+q*s)%(q*m)=t+q*((j+s)%m) := by
  let r := (j+s)%m
  let k := (j+s)/m
  have dr : r+m*k=j+s := Nat.mod_add_div _ _
  have rb : r<m := Nat.mod_lt _ hm
  have hqr : q*r+q≤q*m := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left q (by omega)
  have sm : t+q*r<q*m := by omega
  have exp : t+q*j+q*s=(t+q*r)+q*m*k := by
    rw [Nat.add_assoc,← Nat.mul_add,← dr,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [exp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]

theorem lift_stability {q m s : Nat} {xs : List Nat} (hq : 0<q) (hm : 0<m)
    (h : ∀ t, t<q → Stable m s (normalizedTerms q t xs)) :
    Stable (q*m) (q*s) xs := by
  intro j hj
  let t := j%q
  let a := j/q
  have tB : t<q := Nat.mod_lt _ hq
  have aB : a<m := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hj)
  have H := h t tB a aB
  rw [count_normalized hq tB,count_normalized hq tB] at H
  have jE : t+q*a=j := Nat.mod_add_div _ _
  rwa [← jE,residue_lift_shift hq hm tB]

end A238822Even.ResidueLift

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
