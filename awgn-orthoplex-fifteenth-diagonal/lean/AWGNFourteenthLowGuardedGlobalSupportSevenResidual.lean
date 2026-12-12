import AWGNFourteenthLowDependentPositiveSupportSevenResidual
import AWGNRegularSupportWeightExtension

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors)

set_option maxHeartbeats 12000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.guarded_global_active_support {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) (dep : B.dependent P) :
    ∃ (g : Fin B.b→R) (a : Fin B.q→R),
      (∀ j,0≤g j) ∧ (∀ j,0≤a j) ∧ (∃ j,0<a j) ∧
      (∀ j,0<a j→(P.cov j).pk.weight=0) ∧
      ∀ u,coordinates (fun i=>v (B.D i)) g u+coordinates (fun i=>(P.cov i).pk.val) a u=0 := by
  classical
  obtain ⟨z,E,Ei,Ez,c,c0,⟨r,rp⟩,cz,_,_⟩ := B.active_positive_dependence P dep
  let g : Fin B.b→R := fun i=>c (Fin.castAdd z i)
  let b : Fin z→R := fun i=>c (Fin.natAdd B.b i)
  let a := extendRegularWeight E b
  have az j : a (E j)=b j := extend_regular_weight_at_active E Ei b j
  have zi j (n : ¬∃ i,E i=j) : a j=0 :=
    extend_regular_weight_at_inactive E b j (fun i e=>n ⟨i,e⟩)
  refine ⟨g,a,(fun i=>c0 _),?_,⟨E r,by rw [az];exact rp⟩,?_,?_⟩
  · intro j
    by_cases h : ∃ i,E i=j
    · obtain ⟨i,rfl⟩ := h;rw [az];exact c0 _
    · rw [zi j h]; exact AwgnFieldToolkit.le_refl
  · intro j pos
    by_cases h : ∃ i,E i=j
    · obtain ⟨i,rfl⟩ := h;exact Ez i
    · have Z := zi j h
      grind only
  · intro u
    have G := congrFun cz u
    rw [AwgnFieldProjection.join_coordinates] at G
    change coordinates _ g u+coordinates _ b u=0 at G
    have H := congrFun (extend_regular_weight_coordinates E b (fun i=>(P.cov i).pk.val)) u
    change coordinates _ a u=coordinates _ b u at H
    rwa [H]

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
