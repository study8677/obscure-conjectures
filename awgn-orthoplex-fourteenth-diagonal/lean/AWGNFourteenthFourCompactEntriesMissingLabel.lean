import AWGNFourteenthTwoPairsTwoGuardCircuitDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem FourteenthLowFamilyLabelsSevenResidual.four_compact_entries_missing_label {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=2)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (I : Fin 4→Fin (B.q+(B.b+f))) :
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) →
    (∀ i,(I i).val<B.q+B.b) ∧ (∃ j : Fin (B.q+B.b),∀ i,(I i).val≠j.val) := by
  intro g Iz
  have comp (j : Fin (B.q+(B.b+f))) : g j=0→j.val<B.q+B.b := by
    refine Fin.addCases (motive:=fun j=>g j=0→j.val<B.q+B.b) ?_ ?_ j
    · intro j _
      change j.val<B.q+B.b
      have h:=j.isLt
      omega
    · intro j
      refine Fin.addCases (motive:=fun j=>g (Fin.natAdd B.q j)=0→(Fin.natAdd B.q j).val<B.q+B.b) ?_ ?_ j
      · intro j _
        change B.q+j.val<B.q+B.b
        have h:=j.isLt
        omega
      · intro _ e
        simp only [g,Fin.addCases_right] at e
        grind only
  let J (i : Fin 4) : Fin (B.q+B.b) := ⟨(I i).val,comp _ (Iz i)⟩
  refine ⟨fun i=>comp _ (Iz i),?_⟩
  classical
  apply Classical.byContradiction
  intro H
  have onto (j : Fin (B.q+B.b)) : ∃ i,J i=j := by
    apply Classical.byContradiction
    intro no
    apply H
    exact ⟨j,fun i e=>no ⟨i,Fin.ext e⟩⟩
  have cap := fin_surjective_length_le J onto
  omega

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
