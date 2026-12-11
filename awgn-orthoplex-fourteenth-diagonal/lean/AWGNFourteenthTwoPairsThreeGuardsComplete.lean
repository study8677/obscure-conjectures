import AWGNFourteenthOneActivatedLastSingleSpareTightened
import AWGNFourteenthRepeatedHeadRetainedLastComplete
import AWGNFourteenthTwoActivatedThenOneSpareLocalOnly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 27000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.one_activated_then_two_spares_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2) (ij : i≠j) (iz : (P.cov i).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSevenResidual base Z B.F f ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F f) ∨
    (∃ g : Nat,0<g ∧ Nonempty (DependentSizedSubtargetWitness g (fun D=>D∈base) Z B.F f)) := by
  rcases H.one_activated_last_single_spare_only_repeated_pending l li dl cross rank ij iz r rp relA K0 sp yl with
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
    three|two|one|⟨jz,rB,rpB,rL⟩
  · exact Or.inr (Or.inr ⟨3,by omega,three⟩)
  · exact Or.inr (Or.inl two)
  · exact Or.inl one
  rcases H.retained_absorbs_last_after_repeated_head_six (l k) (l k') ij (dl 0 k') (fun e=>kk (li e))
    (cross 0 k') ort rank iz jz r rp relA σ ss O oz c cp anti J H2 time rB rpB rL K0 sp yl with two|one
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
