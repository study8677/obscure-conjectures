import AWGNTwoHeadGuardCircuitWeightSplit
import AWGNFourteenthHeightEightSecondaryMixedAllPair
import AWGNFourteenthHeightEightFourGuardTwoActivatedBothSingleHead

import AWGNFourteenthHeightEightFourGuardTwoActivatedReduction
import AWGNFourteenthHeightEightFourGuardTwoActivatedBoth
import AWGNFourteenthHeightEightFourGuardTwoActivatedSingle
import AWGNFourteenthRepeatedOneAfterFamilyScheduled
import AWGNFourteenthRepeatedFamilyRetainedLastHeightEight
import AWGNFourteenthFamilyRetainedDisjointSpareHeightEight
import AWGNFourteenthHeightEightActivatedThenOneSpareLocalOnly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_four_guard_two_activated_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 2→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2) (ij : i≠j) (iz : (P.cov i).pk.weight=0)
    (r : Fin 2→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)):
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  rcases H.height_eight_four_guard_two_activated_reduction l li dl cross rank K0 sp yl with
    done|one|⟨σ,ss,O,a,I,c,_lo,_hi,Ii,Iz,cp,cz,bas,ort,_full,used⟩
  · exact Or.inl done
  · exact Or.inr (Or.inr (Or.inr one))
  by_cases both : ∀ k : Fin 2,∃ i,I i=Fin.natAdd 2 (Fin.castAdd f k)
  · rcases H.height_eight_four_guard_two_activated_both l li dl cross rank ij iz r rp relA σ ss O K0 sp yl
      I Ii c cp Iz cz bas ort both with two|one
    · exact Or.inr (Or.inr (Or.inl two))
    · exact Or.inr (Or.inr (Or.inr one))
  obtain ⟨i₀,k,ik⟩ := used
  let k' : Fin 2 := if k=0 then 1 else 0
  have kk : k≠k' := by
    have all : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
    rcases all k with e|e <;> dsimp [k'] <;> rw [e] <;> decide
  have no i : I i≠Fin.natAdd 2 (Fin.castAdd f k') := by
    intro E
    apply both
    intro q
    have all : ∀ x : Fin 2,x=0 ∨ x=1 := by decide
    rcases all k with rfl|rfl <;> rcases all q with rfl|rfl
    · exact ⟨i₀,ik⟩
    · exact ⟨i,E⟩
    · exact ⟨i,E⟩
    · exact ⟨i₀,ik⟩
  rcases H.height_eight_four_guard_two_activated_single l li dl cross rank σ ss O K0 sp yl I Ii c cp k k' kk
      Iz cz bas ort ⟨i₀,ik⟩ no with one|⟨rest,ortG⟩
  · exact Or.inr (Or.inr (Or.inr one))
  rcases rest with ⟨oz,c',cp',anti,oy,oj⟩|⟨z,u,up,rel,oy⟩
  · obtain ⟨J,H2,time⟩ := H.head_absorbs_one_after_family_scheduled (l k) (fun u=>dl u k) (fun u=>cross u k)
      σ ss O oz c' cp' anti oy oj K0 sp
    let D : Fin 3→Fin B.b := Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>l k)
    have sep a : D a≠l k' := Fin.addCases (m:=2) (n:=1) (motive:=fun a=>D a≠l k')
      (fun a=>by simpa only [D,Fin.addCases_left] using dl a k')
      (fun _=>by simpa only [D,Fin.addCases_right] using (fun e=>kk (li e) : l k≠l k')) a
    have orth a : dot (v (B.D (D a))) (v (B.D (l k')))=0 :=
      Fin.addCases (m:=2) (n:=1) (motive:=fun a=>dot (v (B.D (D a))) (v (B.D (l k')))=0)
        (fun a=>by simpa only [D,Fin.addCases_left] using cross a k')
        (fun _=>by simpa only [D,Fin.addCases_right] using ortG) a
    rcases H2.height_eight_guards_activated_then_one_spare_local_only (l k') sep orth (by omega) (by decide) K0 sp yl with
      three|two|one|⟨jz,rB,rpB,rL⟩
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl two))
    · exact Or.inr (Or.inr (Or.inr one))
    rcases H.height_eight_retained_absorbs_last_after_repeated_family (l k) (l k') ij (fun a=>dl a k') (fun e=>kk (li e))
      (fun a=>cross a k') ortG (by omega) iz jz r rp relA σ ss O oz c' cp' anti J H2 time rB rpB rL K0 sp yl with two|one
    · exact Or.inr (Or.inr (Or.inl two))
    · exact Or.inr (Or.inr (Or.inr one))
  · let g : Fin 1→Fin B.b := fun _=>l k
    let w : Fin 1→R := fun _=>u
    have rel' : (P.cov j).pk.val=(fun a=> -(coordinates (fun b=>v (B.D (g b))) w a)) := by
      funext a
      have he := rel a
      simp only [g,w,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      grind only
    have guardA : dot (v (B.D (l k))) (P.cov i).pk.val=0 := by
      let X := fun j=>v (B.D (d j))
      have e : (P.cov i).pk.val=(fun p=>(-1:R)*coordinates X r p) := by
        rw [relA];funext p;dsimp [X];grind only
      rw [e,dot_scale_right_real,AwgnFieldProjection.dot_coordinates]
      have z : (fun j=>r j*dot (v (B.D (l k))) (X j))=(fun _=>0) := by
        funext j
        rw [dot_comm (v (B.D (l k))),show dot (X j) (v (B.D (l k)))=0 from cross j k,AwgnFieldToolkit.mul_zero]
      rw [z,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.mul_zero]
    rcases H.height_eight_family_retained_absorbs_proper_subset_last_spare_complete g (fun _ _ _=>Subsingleton.elim _ _) ij
      (fun a _=>dl a k) (fun a _=>cross a k) (by omega) iz z r rp relA w (fun _=>up) rel'
      (fun _=>guardA) (fun _=>oy) (l k') (fun a=>dl a k') (fun _ e=>kk (li e)) (fun a=>cross a k') (fun _=>ortG) K0 sp yl
      with three|two|one
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl two))
    · exact Or.inr (Or.inr (Or.inr one))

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
