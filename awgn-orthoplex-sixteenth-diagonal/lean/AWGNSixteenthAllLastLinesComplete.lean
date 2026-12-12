import AWGNSixteenthFiveTailExactUntilLastPair
import AWGNSixteenthRetunedLineDisjointComplete
import AWGNSixteenthTwoHistoryLineComplete
import AWGNSixteenthFourTailExactUntilPlaneAndLine
import AWGNSampledSubtargetWitnessUnbase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

variable {m n f h : Nat} {base : List (CentroidBlock m)}
  {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+8)→R}
  {B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=8) base ω v h}
  {Z : Nat→CentroidBlock m→Fin (n+8)→R} {s : Nat→R} {K : R}
  {P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=8) (fun D=>D∈base) Z s K B.A ω v B.l}

set_option maxHeartbeats 13000000 in
theorem FiveTailRetunedHistoryLinePacket.exact_target_eight
    {y : Fin f→Fin (n+8)→R} {q d : Nat} {C : Fin q→Fin B.q} {D₀ : Fin d→Fin B.b}
    (J : FiveTailRetunedHistoryLinePacket P (y:=y) C D₀)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a)) :
    ∃ a,Nonempty (DependentSizedSubtargetWitness a (fun D=>D∈base) Z B.F ((q+d)+f)) := by
  by_cases hist : ∃ i,J.pair.I i=Fin.castAdd (d+f) 0
  · exact J.history_exact_target_eight K0 sp yl hist
  · exact J.disjoint_pair_complete_eight K0 sp yl (fun i e=>hist ⟨i,e⟩)

theorem LowFamilyLabelsAnyResidual.five_tail_exact_target_eight
    (B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=8) base ω v h)
    (ha : B.a=5) (hb : B.b≤2) (hc : 5≤B.q+B.b)
    (P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=8) (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+8)→R)
    (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a)) :
    ∃ a,Nonempty (DependentSizedSubtargetWitness a (fun D=>D∈base) Z B.F (B.q+(B.b+f)-3)) := by
  rcases B.five_tail_exact_until_last_pair_eight ha hb hc P K0 sp y yl with w|w|w
  · exact w
  · obtain ⟨q,d,C,D,eq,_,ρ,rs,⟨J⟩⟩ := w
    obtain ⟨a,⟨w⟩⟩ := J.exact_target_eight K0 (fun t=>sp (ρ t))
      (fun i a=>limit_along_strict_steps _ _ (yl i a) ρ rs)
    have e : (q+d)+f=B.q+(B.b+f)-3 := by omega
    exact ⟨a,⟨e ▸ (w.unbaseSampled ρ rs)⟩⟩
  · obtain ⟨q,d,C,D,eq,_,⟨J⟩⟩ := w
    obtain ⟨a,w⟩ := J.exact_target_eight K0 sp yl
    have e : ((q+d)+1)+f=B.q+(B.b+f)-3 := by omega
    exact ⟨a,e ▸ w⟩

theorem LowFamilyLabelsAnyResidual.four_tail_exact_or_plane_eight
    (B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=8) base ω v h)
    (ha : B.a=4) (hc : 6≤B.q+B.b)
    (P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=8) (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+8)→R)
    (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a)) :
    (∃ a,Nonempty (DependentSizedSubtargetWitness a (fun D=>D∈base) Z B.F (B.q+(B.b+f)-4))) ∨
    (∃ q d, ∃ (C : Fin q→Fin B.q) (D₀ : Fin d→Fin B.b), q+d=B.q+B.b-3 ∧
      ∃ ρ : Nat→Nat, ∃ rs : AwgnBisection.StrictSteps ρ,
        Nonempty (RetunedHistoryPlanePacket (P.rebase ρ rs) (y:=y) C D₀)) ∨
    (∃ q d, ∃ (C : Fin q→Fin B.q) (D₀ : Fin d→Fin B.b), q+d=B.q+B.b-4 ∧
      Nonempty (TwoHistoryPlanePacket P (y:=y) C D₀)) := by
  cases B.four_tail_exact_until_plane_and_line_eight ha hc P K0 sp y yl with
  | complete w => exact Or.inl ⟨_,w⟩
  | @oneLine q d C D card raw ρ rs w =>
    obtain ⟨J⟩ := w
    obtain ⟨a,⟨K⟩⟩ := J.exact_target_eight K0 (fun t=>sp (ρ t))
      (fun i a=>limit_along_strict_steps _ _ (yl i a) ρ rs)
    have e : (q+d)+f=B.q+(B.b+f)-4 := by omega
    exact Or.inl ⟨a,⟨e ▸ (K.unbaseSampled ρ rs)⟩⟩
  | @twoLine q d C D card raw w =>
    obtain ⟨J⟩ := w
    obtain ⟨a,K⟩ := J.exact_target_eight K0 sp yl
    have e : ((q+d)+1)+f=B.q+(B.b+f)-4 := by omega
    exact Or.inl ⟨a,e ▸ K⟩
  | onePlane card ρ rs w => exact Or.inr (Or.inl ⟨_,_,_,_,card,ρ,rs,w⟩)
  | twoPlane card w => exact Or.inr (Or.inr ⟨_,_,_,_,card,w⟩)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
