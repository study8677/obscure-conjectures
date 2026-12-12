import Lean

namespace A238822Even

theorem conjugate_zero_residue {q m r : Nat} (hq : 0<q)
    (_hmul : r<q*m) (h : r%q=0) :
    (q*m-r)%q=0 ∧ (q*m-r)/q=m-r/q := by
  have dr := Nat.mod_add_div r q
  rw [h,Nat.zero_add] at dr
  have e : q*m-r=0+q*(m-r/q) := by
    rw [Nat.zero_add,Nat.mul_sub_left_distrib,dr]
  rw [e,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hq]
  simp

theorem conjugate_nonzero_residue {q m r : Nat} (hq : 0<q)
    (hmul : r<q*m) (h : r%q≠0) :
    (q*m-r)%q=q-r%q ∧ (q*m-r)/q=m-1-r/q := by
  have remLt := Nat.mod_lt r hq
  have remPos : 0<r%q := by omega
  have dr := Nat.mod_add_div r q
  have jLt : r/q<m := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hmul)
  have mPos : 0<m := Nat.zero_lt_of_lt jLt
  have hM : q*(m-1)+q=q*m := by
    rw [← Nat.mul_succ,show (m-1).succ=m by omega]
  have hJ : q*(r/q)≤q*(m-1) := Nat.mul_le_mul_left q (by omega)
  have e : q*m-r=(q-r%q)+q*(m-1-r/q) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [e,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hq]
  have eLt : q-r%q<q := by omega
  rw [Nat.mod_eq_of_lt eLt,Nat.div_eq_of_lt eLt,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem self_conjugate_residue {q m r : Nat} (hq : 0<q) (hr : r<q*m) :
    (q*m-r)%q=r%q ↔ r%q=0 ∨ 2*(r%q)=q := by
  by_cases h : r%q=0
  · rw [(conjugate_zero_residue hq hr h).1,h]
    simp
  · rw [(conjugate_nonzero_residue hq hr h).1]
    have lt := Nat.mod_lt r hq
    omega

end A238822Even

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
