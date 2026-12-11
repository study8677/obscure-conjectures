import AWGNFivePairsAfterGuardAbsorptionHistoryLineRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem five_pair_line_zero_weight_labels {f : Nat}
    (h : R) (b : Fin 4→R)
    (i j : Fin ((4+f)+1)) (ij : i≠j) :
    let g : Fin ((4+f)+1)→R := Fin.cases h (Fin.addCases b (fun _ : Fin f=>(1:R)))
    g i=0→g j=0→
    (i=0 ∧ ∃ k : Fin 4,j=(Fin.castAdd f k).succ ∧ h=0 ∧ b k=0) ∨
    (j=0 ∧ ∃ k : Fin 4,i=(Fin.castAdd f k).succ ∧ h=0 ∧ b k=0) ∨
    ∃ u v : Fin 4,u≠v ∧ i=(Fin.castAdd f u).succ ∧ j=(Fin.castAdd f v).succ ∧ b u=0 ∧ b v=0 := by
  intro g hi hj
  have each i : g i=0→i=0 ∨ ∃ k : Fin 4,i=(Fin.castAdd f k).succ ∧ b k=0 := by
    exact Fin.cases (motive:=fun i=>g i=0→i=0 ∨ ∃ k : Fin 4,i=(Fin.castAdd f k).succ ∧ b k=0)
      (fun _=>Or.inl rfl)
      (fun j=>Fin.addCases (motive:=fun j=>g j.succ=0→j.succ=0 ∨ ∃ k : Fin 4,j.succ=(Fin.castAdd f k).succ ∧ b k=0)
        (fun k hz=>Or.inr ⟨k,rfl,by simpa only [g,Fin.cases_succ,Fin.addCases_left] using hz⟩)
        (fun k hz=>by
          have z : (1:R)=0 := by simpa only [g,Fin.cases_succ,Fin.addCases_right] using hz
          grind only) j) i
  rcases each i hi with rfl|⟨u,hu,uz⟩
  · rcases each j hj with rfl|⟨v,hv,vz⟩
    · exact (ij rfl).elim
    · exact Or.inl ⟨rfl,v,hv,hi,vz⟩
  · rcases each j hj with rfl|⟨v,hv,vz⟩
    · exact Or.inr (Or.inl ⟨rfl,u,hu,hj,uz⟩)
    · exact Or.inr (Or.inr ⟨u,v,fun a=>ij (hu.trans (by rw [a,←hv])),hu,hv,uz,vz⟩)

theorem compact_zero_limit_of_zero_profile_seven {d : Nat}
    (P : Nat→Fin d→R) (w : Nat→R) (c : R) (cp : 0<c)
    (wL : RealConverges w c) (xL : ∀ j,RealConverges (fun t=>w t*P t j) 0) :
    ∀ j,RealConverges (fun t=>P t j) 0 := by
  intro j
  have T := recovery_limit_when_weight_positive _ _ _ _ cp wL (xL j)
  have E : (0:R)/c=0 := by
    have g := AwgnFieldToolkit.div_mul_cancel (a:=(0:R)) (show c≠0 by grind only)
    have i := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
    have H := congrArg (fun x:R=>x*(1/c)) g
    grind only
  rwa [E] at T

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
