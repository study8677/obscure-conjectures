import AWGNTwelfthTwoPairsThreeGuardsOnlyOneConsumed
import AWGNTwelfthOneActivatedLastSingleSpareTightened
import AWGNTwelfthRepeatedHeadRetainedLastComplete
import AWGNTwelfthTwoActivatedThenOneSpareLocalOnly
import AWGNTwelfthTwoPairsThreeGuardWitnessEnergy
import AWGNTwelfthTwoActivatedThenOneSpare
import AWGNTwelfthTwoMacroAllGuardsLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 27000000 in
theorem TenthLowFamilyLabelsSixResidual.two_pairs_three_guards_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=3) (hh : h=7)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    (∃ g : Nat,0<g ∧ Nonempty (DependentSizedSubtargetWitness g (fun D=>D∈base) Z B.F (f+1))) := by
  rcases B.two_pairs_three_guards_only_one_consumed hq hb hh P K0 sp y yl with one|two|many|
    ⟨i,j,d,l,u,ij,li,dl,cross,iz,up,rel,⟨H⟩⟩
  · exact Or.inl one
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr many)
  have rank : B.k i+B.k j=2 := by
    have cnt := B.two_tail_count hq i j ij
    have ht := B.height_count
    omega
  rcases H.one_activated_last_single_spare_only_repeated_pending l li dl cross rank ij iz u up rel K0 sp yl with
    four|three|two|one|⟨k,k',kk,ort,σ,ss,O,⟨J,H2,time⟩,oz,c,cp,anti⟩
  · exact Or.inr (Or.inr ⟨4,by omega,four⟩)
  · exact Or.inr (Or.inr ⟨3,by omega,three⟩)
  · exact Or.inr (Or.inl two)
  · exact Or.inl one
  let D : Fin 2→Fin B.b := Fin.cases (d 0) (fun _ : Fin 1=>l k)
  have sep a : D a≠l k' := Fin.cases (motive:=fun a=>D a≠l k') (dl 0 k') (fun _ e=>kk (li e)) a
  have orth a : dot (v (B.D (D a))) (v (B.D (l k')))=0 :=
    Fin.cases (motive:=fun a=>dot (v (B.D (D a))) (v (B.D (l k')))=0) (cross 0 k') (fun _=>ort) a
  rcases H2.two_guards_activated_then_one_spare_local_only (l k') sep orth rank K0 sp yl with
    three|two|one|⟨jz,r,rp,rL⟩
  · exact Or.inr (Or.inr ⟨3,by omega,three⟩)
  · exact Or.inr (Or.inl two)
  · exact Or.inl one
  rcases H.retained_absorbs_last_after_repeated_head_six (l k) (l k') ij (dl 0 k') (fun e=>kk (li e))
    (cross 0 k') ort rank iz jz u up rel σ ss O oz c cp anti J H2 time r rp rL K0 sp yl with two|one
  · exact Or.inr (Or.inl two)
  · exact Or.inl one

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
