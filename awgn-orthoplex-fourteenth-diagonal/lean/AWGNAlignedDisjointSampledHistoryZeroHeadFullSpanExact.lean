import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven
import AWGNAlignHistoricalOffsetActivation
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem aligned_disjoint_sampled_history_zero_head_full_span_exact {m n f a b e h : Nat}
    {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {D : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L W0 ω v σ) (xz : X.val=(fun _=>0))
    (U : ActivatedSimplexGuards (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o (fun D=>D∈base)
      (fun t=>s (L.σ (σ t))) K H Q S G
      (physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈base) s K H Q S G
        (fun t=>L.σ (σ t)) (strict_steps_compose_sequences L.σ σ L.ss ss) fr) B D)
    (ap : 0<a) (bp : 0<b)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (bg : ∀ b,B b∈base) (bi : Function.Injective B) (ba : ∀ b a,B b≠A a)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i a,F i≠A a) (fb : ∀ i b,F i≠B b)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : e+h=7)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (W0 a) (E b)=0) (ey : ∀ a b,dot (E a) (y b)=0)
    (di : CoordinateIndependent D) (dw : ∀ a b,dot (W0 a) (D b)=0) (dy : ∀ a b,dot (D a) (y b)=0)
    (ed : ∀ a b,dot (E a) (D b)=0)
    (cross : ∀ U' : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D,
      ∀ (ρ : Nat→Nat), StrictSteps ρ → ∀ Y : HistoricalCompactOn U' W0 ω v ρ,
      ∀ ψ : Nat→Nat,StrictSteps ψ→(∀ t,L.σ (σ (ψ t))=U'.σ (ρ t))→∀ i,dot (E i) Y.val=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+2)) := by
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let φ := fun t=>σ (U.σ t)
  have fs : StrictSteps φ := strict_steps_compose_sequences σ U.σ ss U.ss
  let La := L.alongSixResidual φ fs
  let Ua := U.unbaseSixResidual (fr:=fr) τ ts
  have tEq t : Ua.σ t=La.σ t := rfl
  let Ua' := Ua.withExactScheduleSix La.σ tEq
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ua'.compactOn_some WL bg bi sp ω v iw iv
  let η := fun t=>U.σ (δ t)
  have es : StrictSteps η := strict_steps_compose_sequences U.σ δ U.ss ds
  let Xa := X.along η es
  let X' : HistoricalCompactOn La W0 ω v δ :=
    ⟨Xa.weight,Xa.val,Xa.block,Xa.limW,Xa.limV,Xa.global,Xa.mass,Xa.orthW,Xa.orthE,Xa.polar⟩
  have vx : X'.val=(fun _=>0) := xz
  let J := joinVectors E D
  have ji := AwgnFieldProjection.independent_orthogonal_join E D ei di ed
  have jw a b : dot (W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using ew a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using dw a b) b
  have jx a : dot (J a) X'.val=0 := by rw [vx];exact AwgnFieldProjection.dot_zero_right _
  have jy a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using cross Ua' δ ds Y η es (fun _=>rfl) a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have jyf a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using ey a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using dy a b) a
  exact aligned_two_history_arbitrary_arity_full_span_terminal_seven La Ua tEq δ ds X' Y
    ap bp ag bg ai bi ba F fg fi fa fb y yl dim ji jw jx jy jyf WL sp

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
