import AWGNFourteenthAfterLoneGuardFourSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)

theorem one_guard_circuit_labels_seven {a b z : Nat} (hb : b=1)
    (I : Fin a→Fin (b+z)) (Ii : Function.Injective I) :
    (∃ J : Fin a→Fin z,Function.Injective J ∧ ∀ i,I i=Fin.natAdd b (J i)) ∨
    (∃ d : Fin b,∃ l : Fin a,I l=Fin.castAdd z d ∧
      ∀ i,i≠l→∃ j,I i=Fin.natAdd b j) := by
  classical
  by_cases h : ∃ d : Fin b,∃ l : Fin a,I l=Fin.castAdd z d
  · obtain ⟨d,l,dl⟩ := h
    refine Or.inr ⟨d,l,dl,?_⟩
    intro i ne
    have H : ∀ u : Fin (b+z),I i=u→∃ j:Fin z,I i=Fin.natAdd b j := by
      intro u
      refine Fin.addCases (motive:=fun u=>I i=u→∃ j:Fin z,I i=Fin.natAdd b j) ?_ ?_ u
      · intro d' eq
        have same : d'=d := Fin.ext (by have x:=d'.isLt;have y:=d.isLt;omega)
        exact (ne (Ii (eq.trans ((congrArg (Fin.castAdd z) same).trans dl.symm)))).elim
      · exact fun j h=>⟨j,h⟩
    exact H _ rfl
  · have H i : ∃ j : Fin z,I i=Fin.natAdd b j := by
      have K : ∀ u : Fin (b+z),I i=u→∃ j : Fin z,I i=Fin.natAdd b j := by
        intro u
        exact Fin.addCases (motive:=fun u=>I i=u→∃ j : Fin z,I i=Fin.natAdd b j)
          (fun d dl=>(h ⟨d,i,dl⟩).elim) (fun j e=>⟨j,e⟩) u
      exact K _ rfl
    let J i := Classical.choose (H i)
    have K i : I i=Fin.natAdd b (J i) := Classical.choose_spec (H i)
    exact Or.inl ⟨J,fun i j h=>Ii ((K i).trans ((congrArg (Fin.natAdd b) h).trans (K j).symm)),K⟩

theorem FourteenthLowFamilyLabelsSevenResidual.lone_guard_short_circuit_labels_seven {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hb : B.b=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (H : B.LoneGuardShortCircuit P) :
    ∃ (z : Nat) (E : Fin z→Fin B.q),Function.Injective E ∧ (∀ i,(P.cov (E i)).pk.weight=0) ∧
      let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
      ∃ (a : Nat) (I : Fin a→Fin (B.b+z)) (c : Fin a→R),
        (a=2 ∨ a=3) ∧ Function.Injective I ∧ (∀ i,0<c i) ∧ coordinates (fun i=>D (I i)) c=(fun _=>0) ∧
        (∀ j,(∀ i,I i≠j)→∀ i,dot (D (I i)) (D j)=0) ∧
        ((∃ J : Fin a→Fin z,Function.Injective J ∧ ∀ i,I i=Fin.natAdd B.b (J i)) ∨
         (∃ d : Fin B.b,∃ l : Fin a,I l=Fin.castAdd z d ∧ ∀ i,i≠l→∃ j,I i=Fin.natAdd B.b j)) := by
  obtain ⟨z,E,Ei,Ez,a,I,c,lo,hi,Ii,cp,cz,_bi,out⟩ := H
  refine ⟨z,E,Ei,Ez,a+1,I,c,by omega,Ii,cp,cz,out,?_⟩
  exact one_guard_circuit_labels_seven hb I Ii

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
