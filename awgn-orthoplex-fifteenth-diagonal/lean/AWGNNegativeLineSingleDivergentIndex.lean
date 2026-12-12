import AWGNCompactOneSidedLineFamily

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- In a separated one-sided line, finite sites never supply the unique zero
compact weight: it belongs to the new head or to a retained simplex. -/
theorem one_sided_line_divergent_index_routes {q f : Nat}
    (h c : R) (w z : Fin q→R) (y : Fin f→R)
    (wy : Fin ((q+f)+1)→R := Fin.cases h (Fin.addCases w (fun _ : Fin f=>(1:R))))
    (zy : Fin ((q+f)+1)→R := Fin.cases c (Fin.addCases z y))
    (Q : Fin ((q+f)+1)→Prop)
    (H : ∃ i,wy i=0 ∧ zy i<0 ∧ ∀ j,j≠i→0<wy j ∧ zy j=0 ∧ Q j)
    (we : wy=Fin.cases h (Fin.addCases w (fun _ : Fin f=>(1:R))) := by rfl)
    (ze : zy=Fin.cases c (Fin.addCases z y) := by rfl) :
    ((h=0 ∧ c<0 ∧ (∀ j,0<w j ∧ z j=0 ∧ Q (Fin.castAdd f j).succ) ∧
      (∀ j,y j=0 ∧ Q (Fin.natAdd q j).succ)) ∨
     ∃ i,w i=0 ∧ z i<0 ∧ 0<h ∧ c=0 ∧ Q 0 ∧
      (∀ j,j≠i→0<w j ∧ z j=0 ∧ Q (Fin.castAdd f j).succ) ∧
      (∀ j,y j=0 ∧ Q (Fin.natAdd q j).succ)) := by
  rw [we,ze] at H
  obtain ⟨i,wi,zi,P⟩ := H
  have case0 : i=0 ∨ ∃ j : Fin (q+f),i=j.succ :=
    Fin.cases (motive:=fun x=>x=0 ∨ ∃ j : Fin (q+f),x=j.succ) (Or.inl rfl) (fun j=>Or.inr ⟨j,rfl⟩) i
  rcases case0 with h0|⟨j,rfl⟩
  · subst i
    exact Or.inl ⟨wi,zi,
      (fun j=>by simpa only [Fin.cases_succ,Fin.addCases_left] using P (Fin.castAdd f j).succ (Fin.succ_ne_zero _)),
      (fun j=>by
        have H := P (Fin.natAdd q j).succ (Fin.succ_ne_zero _)
        exact ⟨by simpa only [Fin.cases_succ,Fin.addCases_right] using H.2.1,H.2.2⟩)⟩
  · have side : (∃ a : Fin q,j=Fin.castAdd f a) ∨ ∃ b : Fin f,j=Fin.natAdd q b :=
      Fin.addCases (motive:=fun j=>(∃ a : Fin q,j=Fin.castAdd f a) ∨ ∃ b : Fin f,j=Fin.natAdd q b)
        (fun a=>Or.inl ⟨a,rfl⟩) (fun b=>Or.inr ⟨b,rfl⟩) j
    rcases side with ⟨a,rfl⟩|⟨b,rfl⟩
    · have hd := P 0 (Ne.symm (Fin.succ_ne_zero _))
      refine Or.inr ⟨a,?_,?_,hd.1,hd.2.1,hd.2.2,?_,?_⟩
      · simpa only [Fin.cases_succ,Fin.addCases_left] using wi
      · simpa only [Fin.cases_succ,Fin.addCases_left] using zi
      · intro k ne
        have nq : (Fin.castAdd f k).succ≠(Fin.castAdd f a).succ := by
          intro h
          apply ne
          exact Fin.ext (Nat.succ.inj (congrArg (fun v : Fin ((q+f)+1)=>v.val) h))
        simpa only [Fin.cases_succ,Fin.addCases_left] using P _ nq
      · intro k
        have nq : (Fin.natAdd q k).succ≠(Fin.castAdd f a).succ := by
          intro h
          have J := congrArg (fun v : Fin ((q+f)+1)=>v.val) h
          change (q+k.val)+1=a.val+1 at J
          have jt:=a.isLt
          omega
        have H := P _ nq
        exact ⟨by simpa only [Fin.cases_succ,Fin.addCases_right] using H.2.1,H.2.2⟩
    · have X : (1:R)=0 := by simpa only [Fin.cases_succ,Fin.addCases_right] using wi
      grind only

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
