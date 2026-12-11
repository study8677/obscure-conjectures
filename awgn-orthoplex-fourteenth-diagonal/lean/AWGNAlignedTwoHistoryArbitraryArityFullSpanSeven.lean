import AWGNAnyOrthogonalThreeFamilyFullSpanSeven
import AWGNHistoryOneRetainedFinalPlaneSeven
import AWGNTwoAlignedHistoricalOpposedRetune
import AWGNThreeRayPairsExplicit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem aligned_two_history_arbitrary_arity_full_span_terminal_seven {m n a b e h f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {D : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D)
    (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (apos : 0<a) (bpos : 0<b)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (_ai : Function.Injective A) (_bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : e+h=7)
    (DI : CoordinateIndependent (joinVectors E D))
    (DW : ∀ i j,dot (W0 i) (joinVectors E D j)=0)
    (DA : ∀ i,dot (joinVectors E D i) PA.val=0)
    (DB : ∀ i,dot (joinVectors E D i) PB.val=0)
    (DY : ∀ i j,dot (joinVectors E D i) (y j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+2)) := by
  classical
  let good := fun D=>D∈base
  let R' := R0.withExactScheduleSix L.σ time
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Lτ := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let α := fun t=>L.θ (σ t)
  let β := fun t=>R'.θ (σ t)
  let X := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
  let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (β t)
  let J := joinVectors E D
  let N := joinVectors W0 J
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have NI : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 DI DW
  have orth (z : Fin (n+7)→R) (zw : ∀ i,dot (W0 i) z=0) (zd : ∀ i,dot (J i) z=0) i :
      dot (N i) z=0 := Fin.addCases (motive:=fun j=>dot (N j) z=0)
    (fun j=>by simpa only [N,joinVectors,Fin.addCases_left] using zw j)
    (fun j=>by simpa only [N,joinVectors,Fin.addCases_right] using zd j) i
  have cap t i j (ne : i≠j) : dot (Z (τ t) (F i)) (Z (τ t) (F j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun eq=>ne (fi eq))
  have d2 : (n+(e+h))+0=n+7 := by omega
  rcases two_prepared_compact_dim_targets d2 N NI
    (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S (fun t=>sp (τ t)) A B F bg fg ba fa fb
    α β (fun t j=>le_of_lt (R'.tp (σ t) j)) (fun t=>R'.tm (σ t)) PA.block PB.block PA.val PB.val y PA.weight PB.weight
    (orth _ PA.orthW DA) (orth _ PB.orthW DB)
    (fun i j=>orth _ (fun k=>geo.2.2 _ (fg j) _ (yl j) k) (fun k=>DY k j) i)
    PA.mass PB.mass cap PA.limW PB.limW PA.limV PB.limV (fun i j=>Lτ _ _ (yl i j))
    with ok|⟨az,_,_⟩
  · exact ⟨⟨τ,ts,a,b,A,B,apos,bpos,ag,bg,ba,fa,fb,α,β,
      (fun t i=>le_of_lt (L.tp (σ t) i)),(fun t i=>le_of_lt (R'.tp (σ t) i)),(fun t=>L.tm (σ t)),(fun t=>R'.tm (σ t)),
      (by simpa only [show 2+f-0=f+2 by omega] using ok)⟩⟩
  · let Empty : Fin 0→Fin (n+7)→R := fun u=>Fin.elim0 u
    have xz := any_orthogonal_three_family_full_span_seven (by omega : (e+h)+0=7) W0 J Empty geo.1 DI
      (fun _ _ a=>Fin.elim0 a) DW (fun _ a=>Fin.elim0 a) (fun _ a=>Fin.elim0 a)
      PA.val PA.orthW DA (fun a=>Fin.elim0 a)
    exfalso
    have m := PA.mass
    rw [az,xz] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
