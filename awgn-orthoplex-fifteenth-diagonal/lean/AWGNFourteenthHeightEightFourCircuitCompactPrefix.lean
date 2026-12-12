import AWGNFourteenthHeightEightThreeMacroLoneGuardInitialRoutes
import AWGNCompactPrefixFullCircuit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 13000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_eight_four_circuit_compact_prefix {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hs : B.q+B.b=4)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 4→Fin (B.q+(B.b+f))) (c : Fin 4→R),
      Function.Injective I → (∀ i,g (I i)=0) → (∀ i,0<c i) →
      coordinates (fun i=>V (I i)) c=(fun _=>0) →
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
      let le : 4≤B.q+(B.b+f) := by omega
      (∀ i : Fin 4,g (Fin.castLE le i)=0) ∧
      (∀ i : Fin 4,∃ j,I j=Fin.castLE le i) ∧
      ∃ d : Fin 4→R,(∀ i,0<d i) ∧
        coordinates (fun i=>V (Fin.castLE le i)) d=(fun _=>0) ∧
        CoordinateIndependent (fun i : Fin 3=>V (Fin.castLE le i.succ)) := by
  intro V g I c Ii Iz cp cz bas le
  have compact (j : Fin (B.q+(B.b+f))) : g j=0→j.val<4 := by
    refine Fin.addCases (motive:=fun j=>g j=0→j.val<4) ?_ ?_ j
    · intro k _
      change k.val<4
      have p:=k.isLt
      omega
    · intro k
      refine Fin.addCases (motive:=fun k=>g (Fin.natAdd B.q k)=0→(Fin.natAdd B.q k).val<4) ?_ ?_ k
      · intro j _
        change B.q+j.val<4
        have p:=j.isLt
        omega
      · intro j e
        simp only [g,Fin.addCases_right] at e
        exact False.elim ((by grind only : (1:R)≠0) e)
  let p (i : Fin 4) : Fin 4 := ⟨(I i).val,compact _ (Iz i)⟩
  have pi : Function.Injective p := fun _ _ e=>Ii (Fin.ext (congrArg (fun j : Fin 4=>j.val) e))
  have cover i : ∃ j,I j=Fin.castLE le i := by
    obtain ⟨j,e⟩ := fin_self_injection_surjective p pi i
    exact ⟨j,Fin.ext (congrArg (fun j : Fin 4=>j.val) e)⟩
  refine ⟨?_,cover,compact_prefix_full_circuit (a:=3) le V I Ii (fun i=>compact _ (Iz i)) c cp cz bas⟩
  intro i
  obtain ⟨j,e⟩ := cover i
  rw [←e]
  exact Iz j

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
