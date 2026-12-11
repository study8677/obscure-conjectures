import AWGNTwoHeadGuardCircuitWeightSplit
import AWGNFourteenthHeightEightSecondaryMixedAnySparesPair
import AWGNFinitePositiveCircuitReindex

import AWGNFourteenthRepeatedFamilyRetainedTwoHeightEight
import AWGNFourteenthHeightEightHeadAbsorbsAllSpares
import AWGNFourteenthHeightEightFourGuardTwoActivatedSingleOnly
import AWGNFourteenthRepeatedOneAfterFamilyScheduled
import AWGNFourteenthHeightEightActivatedThenOneSpareLocalOnly

import AWGNFourteenthHeightEightFourGuardThirdSingle
import AWGNFourteenthRepeatedThreeRetainedLastHeightEight
import AWGNFourteenthRepeatedFamilyRetainedOneAndSpareHeightEight

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 37000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_four_guard_repeated_complete {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H0 : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (g : Fin B.b) (l : Fin 2→Fin B.b) (li : Function.Injective l) (ij : i≠j)
    (dl : ∀ k a,d k≠l a) (gl' : ∀ a,g≠l a)
    (dort : ∀ k a,dot (v (B.D (d k))) (v (B.D (l a)))=0)
    (gort : ∀ a,dot (v (B.D g)) (v (B.D (l a)))=0)
    (rank : B.k i+B.k j=2) (iz : (P.cov i).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (χ : Nat→Nat) (cs : StrictSteps χ) (O : HistoricalCompactOn H0.stage P.W0 ω v χ)
    (oz : O.weight=0) (r' : R) (rp' : 0<r') (anti : ∀ u,O.val u+r'*v (B.D g) u=0)
    (J0 : Nat)
    (H : LowSomeGuardsInitialActivationSevenResidual B i j (Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g)) P y)
    (timeH : ∀ t,H.stage.σ t=H0.stage.σ (χ (t+J0)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (third : H.FourGuardTwoActivatedSingleResidual l) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  rcases H0.height_eight_four_guard_repeated_third_single g l li ij dl gl' dort gort rank iz r rp relA
    χ cs O oz r' rp' anti J0 H timeH K0 sp yl third with two|one|⟨k,k',kk,ort,σ,ss,O₂,ret⟩
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr one)
  rcases ret with ⟨oz₂,u,up,rel,oy,oj⟩|⟨jz,u,up,rel,oy⟩
  · let d₁ : Fin 2→Fin B.b := Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g)
    have sep a b : d₁ a≠l b := Fin.addCases (m:=1) (n:=1) (motive:=fun a=>d₁ a≠l b)
      (fun k=>by simpa only [d₁,Fin.addCases_left] using dl k b)
      (fun _=>by simpa only [d₁,Fin.addCases_right] using gl' b) a
    have cross a b : dot (v (B.D (d₁ a))) (v (B.D (l b)))=0 :=
      Fin.addCases (m:=1) (n:=1) (motive:=fun a=>dot (v (B.D (d₁ a))) (v (B.D (l b)))=0)
        (fun k=>by simpa only [d₁,Fin.addCases_left] using dort k b)
        (fun _=>by simpa only [d₁,Fin.addCases_right] using gort b) a
    obtain ⟨J₂,H₂,time₂⟩ := H.head_absorbs_one_after_family_scheduled (l k) (fun a=>sep a k)
      (fun a=>cross a k) σ ss O₂ oz₂ u up rel oy oj K0 sp
    let ds : Fin 3→Fin B.b := Fin.addCases (motive:=fun _=>Fin B.b) d₁ (fun _ : Fin 1=>l k)
    have sep₂ a : ds a≠l k' := Fin.addCases (m:=2) (n:=1) (motive:=fun a=>ds a≠l k')
      (fun a=>by simpa only [ds,Fin.addCases_left] using sep a k')
      (fun _=>by simpa only [ds,Fin.addCases_right] using (fun e=>kk (li e) : l k≠l k')) a
    have cross₂ a : dot (v (B.D (ds a))) (v (B.D (l k')))=0 :=
      Fin.addCases (m:=2) (n:=1) (motive:=fun a=>dot (v (B.D (ds a))) (v (B.D (l k')))=0)
        (fun a=>by simpa only [ds,Fin.addCases_left] using cross a k')
        (fun _=>by simpa only [ds,Fin.addCases_right] using ort) a
    rcases H₂.height_eight_guards_activated_then_one_spare_local_only (l k') sep₂ cross₂ (by omega) (by decide) K0 sp yl with
      three|two|one|⟨jz,w,wp,opp⟩
    · exact Or.inl three
    · exact Or.inr (Or.inl two)
    · exact Or.inr (Or.inr one)
    rcases H0.height_eight_retained_absorbs_last_after_three_history g (l k) (l k') ij (fun a=>dl a k') (gl' k') (fun h=>kk (li h))
      (fun a=>dort a k') (gort k') ort rank iz jz r rp relA χ cs O oz r' rp' anti J0 H timeH σ ss O₂ oz₂ u up rel J₂ H₂ time₂
      w wp opp K0 sp yl with two|one
    · exact Or.inr (Or.inl two)
    · exact Or.inr (Or.inr one)
  · exact H0.height_eight_repeated_family_retained_one_and_spare g (l k) ij (fun a=>dl a k) (gl' k)
      (fun a=>dort a k) (gort k) rank iz jz r rp relA χ cs O oz r' rp' anti J0 H timeH
      u up rel oy (l k') (fun a=>dl a k') (gl' k') (fun h=>kk (li h)) (fun a=>dort a k') (gort k') ort K0 sp yl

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
