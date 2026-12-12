import AWGNEighthPairRegularSecondCensus

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

set_option maxHeartbeats 4600000 in
theorem regular_nonzero_two_point_proper_support {r b d : Nat} (sizes : r+b=3) (rp : 0<r)
    (v : Fin b→Fin d→R) (y : Fin d→R) (c : Fin b→R)
    (c0 : ∀ i,0≤c i) (cz : ∃ i,c i=0) (yp : 0<dot y y)
    (anti : y=(fun j=> -(coordinates v c j))) :
    r=1 ∧ b=2 ∧
    ∃ i j : Fin b,i≠j ∧ 0<c i ∧ c j=0 ∧
      (∀ l,l=i ∨ l=j) ∧ y=(fun l=> -(c i*v i l)) := by
  have cp : ∃ i,0<c i := by
    by_cases H : ∃ i,0<c i
    · exact H
    · have E : c=(fun _=>0) := by
        funext i
        have P := c0 i
        have V : ¬0<c i := fun h=>H ⟨i,h⟩
        grind only
      rw [E] at anti
      have O : coordinates v (fun _=>0)=(fun _=>0) := by
        funext j;simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
      rw [O] at anti
      have Y : y=(fun _=>0) := by rw [anti];funext j;grind only
      rw [Y,AwgnFieldProjection.dot_zero_right] at yp
      grind only
  obtain ⟨i,ip⟩ := cp
  obtain ⟨j,jz⟩ := cz
  have ne : i≠j := by intro h;rw [h,jz] at ip;grind only
  have vals : i.val≠j.val := fun h=>ne (Fin.ext h)
  have il := i.isLt
  have jl := j.isLt
  have B : b=2 := by omega
  have Rr : r=1 := by omega
  have covers l : l=i ∨ l=j := by
    by_cases h : l.val=i.val
    · exact Or.inl (Fin.ext h)
    · have P := l.isLt
      exact Or.inr (Fin.ext (by omega))
  refine ⟨Rr,B,i,j,ne,ip,jz,covers,?_⟩
  have E : c=(fun l=>if l=i then c i else 0) := by
    funext l
    rcases covers l with rfl|rfl
    · simp only [ite_true]
    · simp only [Ne.symm ne,ite_false,jz]
  have V := singleton_probe_row_coordinates v i (c i)
  have P : coordinates v c=(fun l=>c i*v i l) := (congrArg (coordinates v) E).trans V
  rw [anti,P]

end AwgnCompletion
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
