import AWGNFourteenthHeightEightSomeGuardsCompactRemaining
import AWGNFourteenthHeightEightFourGuardTwoActivatedPureOpposition

import AWGNFourteenthHeightEightFourGuardTwoActivatedBothAnySupport
import AWGNFourteenthHeightEightFourGuardTwoActivatedReduction

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

def LowSomeGuardsInitialActivationSevenResidual.FourGuardTwoActivatedSingleResidual {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 2→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) : Prop :=
    ∃ σ : Nat→Nat,∃ _ : StrictSteps σ,∃ O : HistoricalCompactOn H.stage P.W0 ω v σ,
      let p := (P.cov j).pk
      let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases (Fin.cases O.val (fun _ : Fin 1=>p.val))
        (Fin.addCases (fun k=>v (B.D (l k))) y)
      let g : Fin (2+(2+f))→R := Fin.addCases (Fin.cases O.weight (fun _ : Fin 1=>p.weight))
        (Fin.addCases (fun _ : Fin 2=>0) (fun _ : Fin f=>1))
      ∃ (a : Nat) (I : Fin (a+1)→Fin (2+(2+f))) (c : Fin (a+1)→R),
        1≤a ∧ a≤3 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
        (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
        (a=3→∀ u,y u=(fun _=>0)) ∧
        (∃ i k,I i=Fin.natAdd 2 (Fin.castAdd f k)) ∧
        ¬(0<extendRegularWeight I c (Fin.castAdd (2+f) (0:Fin 2)) ∧
          0<extendRegularWeight I c (Fin.castAdd (2+f) (1:Fin 2)))

set_option maxHeartbeats 19000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_four_guard_two_activated_single_head_only {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 2→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    H.FourGuardTwoActivatedSingleResidual l := by
  rcases H.height_eight_four_guard_two_activated_reduction l li dl cross rank K0 sp yl with
    many|done|⟨σ,ss,O,a,I,c,lo,hi,Ii,Iz,cp,cz,bas,ort,full,hit⟩
  · exact Or.inl many
  · exact Or.inr (Or.inl done)
  by_cases both : 0<extendRegularWeight I c (Fin.castAdd (2+f) (0:Fin 2)) ∧
      0<extendRegularWeight I c (Fin.castAdd (2+f) (1:Fin 2))
  · exact Or.inr (Or.inl (H.height_eight_four_guard_two_activated_both_heads_any_support l li dl cross rank σ ss O K0 sp yl
      I Ii c cp Iz cz bas ort hit both.1 both.2))
  · exact Or.inr (Or.inr ⟨σ,ss,O,a,I,c,lo,hi,Ii,Iz,cp,cz,bas,ort,full,hit,both⟩)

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
