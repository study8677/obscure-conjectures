import AWGNTwoHeadGuardCircuitWeightSplit
import AWGNFourteenthHeightEightSecondaryMixedAnySparesPair
import AWGNFinitePositiveCircuitReindex

import AWGNFourteenthHeightEightFourGuardOneActivatedAllSingleHead
import AWGNFourteenthRetainedTwoDisjointSpareHeightEight

import AWGNFourteenthHeightEightFourGuardOneActivatedSingle
import AWGNFourteenthRepeatedTwoAfterFamilyScheduled
import AWGNFourteenthRepeatedTwoRetainedLastHeightEight
import AWGNFourteenthHeightEightActivatedThenOneSpareLocalOnly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_four_guard_one_activated_single_head_narrow {m n f h a : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 3→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2) (ij : i≠j) (iz : (P.cov i).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin (a+1)→Fin (2+(3+f))) (Ii : Function.Injective I) (c : Fin (a+1)→R) (cp : ∀ i,0<c i) :
    let p := (P.cov j).pk
    let V : Fin (2+(3+f))→Fin (n+7)→R := Fin.addCases (Fin.cases O.val (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun k=>v (B.D (l k))) y)
    let g : Fin (2+(3+f))→R := Fin.addCases (Fin.cases O.weight (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin 3=>0) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∃ i k,I i=Fin.natAdd 2 (Fin.castAdd f k)) →
    let w := extendRegularWeight I c
    ¬(0<w (Fin.castAdd (3+f) (0:Fin 2)) ∧ 0<w (Fin.castAdd (3+f) (1:Fin 2))) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    ∃ (b : Nat) (d₂ : Fin b→Fin B.b) (l₂ : Fin (3-b)→Fin B.b) (u : Fin b→R),
      b=1 ∧ Function.Injective d₂ ∧ Function.Injective l₂ ∧
      (∀ k a,d₂ k≠l₂ a) ∧ (∀ k a,d k≠d₂ a) ∧ (∀ k a,d k≠l₂ a) ∧
      (∀ k a,dot (v (B.D (d k))) (v (B.D (d₂ a)))=0) ∧
      (∀ k a,dot (v (B.D (d k))) (v (B.D (l₂ a)))=0) ∧
      (∀ k a,dot (v (B.D (d₂ k))) (v (B.D (l₂ a)))=0) ∧
      (∀ k,0<u k) ∧ (∀ k f,dot (v (B.D (d₂ k))) (y f)=0) ∧
      ((O.weight=0 ∧ O.val=(fun j=> -(coordinates (fun k=>v (B.D (d₂ k))) u j)) ∧
        (∀ k,dot (v (B.D (d₂ k))) p.val=0)) ∨
      (p.weight=0 ∧ p.val=(fun j=> -(coordinates (fun k=>v (B.D (d₂ k))) u j)))) := by
  intro p V g Iz cz bas ort use w no
  rcases H.height_eight_four_guard_one_activated_single_head l li dl cross rank ij iz r rp relA σ ss O K0 sp yl
      I Ii c cp Iz cz bas ort use no with three|two|one|⟨b,g',l',u,bc,gi,li',gl,dg,dl',dgO,dlO,glO,up,oy,res⟩
  · exact Or.inl three
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr (Or.inl one))
  rcases bc with b1|rfl
  · have rest : (O.weight=0 ∧ O.val=(fun j=> -(coordinates (fun k=>v (B.D (g' k))) u j)) ∧
          (∀ k,dot (v (B.D (g' k))) p.val=0)) ∨
          (p.weight=0 ∧ p.val=(fun j=> -(coordinates (fun k=>v (B.D (g' k))) u j))) := by
      rcases res with rr|⟨_,rz,re⟩
      · exact Or.inl rr
      · exact Or.inr ⟨rz,re⟩
    exact Or.inr (Or.inr (Or.inr ⟨b,g',l',u,b1,gi,li',gl,dg,dl',dgO,dlO,glO,up,oy,rest⟩))
  rcases res with ⟨oz,anti,oj⟩|⟨bad,_,_⟩
  · obtain ⟨J,H2,time⟩ := H.head_absorbs_two_after_family_scheduled g' gi dg dgO σ ss O oz u up anti oy oj K0 sp
    let D : Fin 3→Fin B.b := Fin.addCases (motive:=fun _=>Fin B.b) d g'
    have sep a : D a≠l' 0 := Fin.addCases (m:=1) (n:=2) (motive:=fun a=>D a≠l' 0)
      (fun a=>by simpa only [D,Fin.addCases_left] using dl' a 0)
      (fun a=>by simpa only [D,Fin.addCases_right] using gl a 0) a
    have orth a : dot (v (B.D (D a))) (v (B.D (l' 0)))=0 :=
      Fin.addCases (m:=1) (n:=2) (motive:=fun a=>dot (v (B.D (D a))) (v (B.D (l' 0)))=0)
        (fun a=>by simpa only [D,Fin.addCases_left] using dlO a 0)
        (fun a=>by simpa only [D,Fin.addCases_right] using glO a 0) a
    rcases H2.height_eight_guards_activated_then_one_spare_local_only (l' 0) sep orth (by omega) (by decide) K0 sp yl with
      three|two|one|⟨jz,rB,rpB,rL⟩
    · exact Or.inl three
    · exact Or.inr (Or.inl two)
    · exact Or.inr (Or.inr (Or.inl one))
    rcases H.height_eight_retained_absorbs_last_after_repeated_two g' (l' 0) ij
      (fun a=>dl' a 0) (fun a=>gl a 0) (fun a=>dlO a 0) (fun a=>glO a 0) (by omega)
      iz jz r rp relA σ ss O oz u up anti J H2 time rB rpB rL K0 sp yl with two|one
    · exact Or.inr (Or.inl two)
    · exact Or.inr (Or.inr (Or.inl one))
  · omega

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
