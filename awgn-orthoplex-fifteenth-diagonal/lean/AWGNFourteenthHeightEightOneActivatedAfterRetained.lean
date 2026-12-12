import AWGNFourteenthHeightEightOneActivatedReduction
import AWGNFourteenthHeightEightOneActivatedBothSparesPairOrSingle
import AWGNFourteenthHeightEightOneActivatedSecondPartition
import AWGNFourteenthHeightEightOneActivatedSingleSpare

import AWGNFourteenthHeightEightOneActivatedNarrowPartition
import AWGNFourteenthRetainedProperSubsetLastSpareCompleteHeightEight

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

def LowSomeGuardsInitialActivationSevenResidual.HeightEightSingleActivationAfterRetainedPending {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) : Prop :=
    (∃ σ : Nat→Nat,∃ _ : StrictSteps σ,∃ O : HistoricalCompactOn H.stage P.W0 ω v σ,
  (B.k j=2 ∧ O.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      ∃ (u : R) (v' : Fin 2→R),0<u ∧ (∀ k,0<v' k) ∧
      (∀ w,O.val w+u*(P.cov j).pk.val w+coordinates (fun k=>v (B.D (l k))) v' w=0) ∧
      CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun k=>v (B.D (l k)))) ∧
      (∀ k,dot (P.cov j).pk.val (y k)=0) ∧ (∀ k u,dot (v (B.D (l k))) (y u)=0))) ∨
    (∃ (k k' : Fin 2),k≠k' ∧ ∃ σ : Nat→Nat,∃ _ : StrictSteps σ,∃ O : HistoricalCompactOn H.stage P.W0 ω v σ,
      let p := (P.cov j).pk
      ((∃ J : Nat,∃ H2 : LowSomeGuardsInitialActivationSevenResidual B i j (Fin.cases (d 0) (fun _ : Fin 1=>l k)) P y,
      ∀ t,H2.stage.σ t=H.stage.σ (σ (t+J))) ∧
      O.weight=0 ∧ (∃ r:R,0<r ∧ (∀ u,O.val u+r*v (B.D (l k)) u=0)) ∧
      dot (v (B.D (l k))) (v (B.D (l k')))=0) ∨
      (B.k j=2 ∧ O.weight=0 ∧ p.weight=0 ∧
        ∃ (u w : R),0<u ∧ 0<w ∧ (∀ a,O.val a+u*p.val a+w*v (B.D (l k)) a=0) ∧
        CoordinateIndependent (Fin.cases p.val (fun _ : Fin 1=>v (B.D (l k)))) ∧
        dot p.val (v (B.D (l k')))=0 ∧ (∀ f,dot p.val (y f)=0) ∧
        (∀ f,dot (v (B.D (l k))) (y f)=0) ∧ dot (v (B.D (l k))) (v (B.D (l k')))=0))

set_option maxHeartbeats 19000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_one_activated_second_after_retained_pending {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=3) (ij : i≠j) (iz : (P.cov i).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    H.HeightEightSingleActivationAfterRetainedPending l := by
  rcases H.height_eight_one_activated_second_narrow_pending l li dl cross rank ij iz r rp relA K0 sp yl with done|two|one|res
  · exact Or.inl done
  · exact Or.inr (Or.inr (Or.inl two))
  · exact Or.inr (Or.inr (Or.inr (Or.inl one)))
  rcases res with tri|⟨k,k',kk,σ,ss,O,second⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl tri))))
  rcases second with repeated|retained|tri
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,k',kk,σ,ss,O,Or.inl repeated⟩))))
  · obtain ⟨z,u,up,rel,oy,ortG⟩ := retained
    let g : Fin 1→Fin B.b := fun _=>l k
    let w : Fin 1→R := fun _=>u
    have rel' : (P.cov j).pk.val=(fun a=> -(coordinates (fun b=>v (B.D (g b))) w a)) := by
      funext a
      have he := rel a
      simp only [g,w,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      grind only
    have relA' : (P.cov i).pk.val=(fun a=> -(r 0*v (B.D (d 0)) a)) := by
      rw [relA];funext a
      simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    have gA (b : Fin 1) : dot (v (B.D (g b))) (P.cov i).pk.val=0 := by
      have c := (dot_comm _ _).trans (cross 0 k)
      change dot (v (B.D (l k))) (v (B.D (d 0)))=0 at c
      rw [relA']
      have H : (fun a=> -(r 0*v (B.D (d 0)) a))=(fun a=> (-r 0)*v (B.D (d 0)) a) := by funext a;grind only
      rw [H,dot_scale_right_real]
      change (-r 0)*dot (v (B.D (l k))) (v (B.D (d 0)))=0
      rw [c,AwgnFieldToolkit.mul_zero]
    rcases H.retained_absorbs_proper_subset_last_spare_complete_six_height_eight g (fun _ _ _=>Subsingleton.elim _ _) ij
      (fun a _=>dl a k) (fun a _=>cross a k) (by omega) iz z r rp relA w (fun _=>up) rel' gA
      (fun _=>oy) (l k') (fun a=>dl a k') (fun _ e=>kk (li e)) (fun a=>cross a k') (fun _=>ortG) K0 sp yl
      with three|two|one
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl two))
    · exact Or.inr (Or.inr (Or.inr (Or.inl one)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,k',kk,σ,ss,O,Or.inr tri⟩))))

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
