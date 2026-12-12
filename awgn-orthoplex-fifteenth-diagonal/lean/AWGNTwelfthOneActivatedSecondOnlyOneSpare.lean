import AWGNTwelfthOneActivatedTwoSpareReduction
import AWGNTwelfthOneActivatedThenBothSpares
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem LowSomeGuardsInitialActivationSixResidual.one_activated_second_only_one_spare_pending {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+6)→R}
    (H : LowSomeGuardsInitialActivationSixResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2) (ij : i≠j) (iz : (P.cov i).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨
    ∃ σ : Nat→Nat,∃ _ : StrictSteps σ,∃ O : HistoricalCompactOn H.stage P.W0 ω v σ,
      let p := (P.cov j).pk
      let V : Fin (2+(2+f))→Fin (n+6)→R := Fin.addCases (Fin.cases O.val (fun _ : Fin 1=>p.val))
        (Fin.addCases (fun k=>v (B.D (l k))) y)
      let g : Fin (2+(2+f))→R := Fin.addCases (Fin.cases O.weight (fun _ : Fin 1=>p.weight))
        (Fin.addCases (fun _ : Fin 2=>0) (fun _ : Fin f=>1))
      ∃ (a : Nat) (I : Fin (a+1)→Fin (2+(2+f))) (c : Fin (a+1)→R),
        1≤a ∧ a≤3 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
        (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
        (a=3→∀ u,y u=(fun _=>0)) ∧
        (∃ k : Fin 2,(∃ i,I i=Fin.natAdd 2 (Fin.castAdd f k)) ∧
          (∀ i,I i≠Fin.natAdd 2 (Fin.castAdd f (if k=0 then 1 else 0)))) := by

  rcases H.one_activated_two_spare_reduction l li dl cross rank K0 sp yl with done|one|⟨σ,ss,O,a,I,c,lo,hi,Ii,Iz,cp,cz,bas,ort,yz,used⟩
  · exact Or.inl done
  · exact Or.inr (Or.inr (Or.inl one))
  by_cases both : ∀ k : Fin 2,∃ i,I i=Fin.natAdd 2 (Fin.castAdd f k)
  · rcases H.one_activated_then_both_spares l li dl cross rank ij iz r rp relA σ ss O K0 sp yl
      I Ii c cp hi Iz cz bas ort yz both with two|one
    · exact Or.inr (Or.inl two)
    · exact Or.inr (Or.inr (Or.inl one))
  · refine Or.inr (Or.inr (Or.inr ⟨σ,ss,O,a,I,c,lo,hi,Ii,Iz,cp,cz,bas,ort,yz,?_⟩))
    obtain ⟨i,k,ik⟩ := used
    refine ⟨k,⟨i,ik⟩,?_⟩
    intro j E
    apply both
    intro q
    have all : ∀ x : Fin 2,x=0 ∨ x=1 := by decide
    rcases all k with rfl|rfl <;> rcases all q with rfl|rfl
    · exact ⟨i,ik⟩
    · exact ⟨j,E⟩
    · exact ⟨j,E⟩
    · exact ⟨i,ik⟩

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
