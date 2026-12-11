import AWGNAnyOrthogonalThreeFamilyFullSpanSeven
import AWGNTwoPreparedCompactDimTargets
import AWGNPreparedAndCenteredOpposedRetuneSeven
import AWGNPreparedSponsorNoReturn
import AWGNTwoMacroSubtargetWitness
import AWGNThreeSimplexRankOneDoubleClosedFive
import AWGNPreparedSingleMergeNoGuardsSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem history_one_retained_full_span_arbitrary_head_seven {m n a b e f : Nat} {base : List (CentroidBlock m)}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (A : Fin a→CentroidBlock m) (apos : 0<a) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (E : Fin e→Fin (n+7)→R)
    (act : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,B i∈base) (_bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (bz : ∀ i,ω (B i)=0) (l : Fin (b+1)→R) (lp : ∀ i,0<l i)
    (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (p : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : e+b=7)
    (DI : CoordinateIndependent (joinVectors E (fun j : Fin b=>v (B j.succ))))
    (DW : ∀ i j,dot (W0 i) (joinVectors E (fun j : Fin b=>v (B j.succ)) j)=0)
    (Dp : ∀ i,dot (joinVectors E (fun j : Fin b=>v (B j.succ)) i) p.val=0)
    (Dy : ∀ i j,dot (joinVectors E (fun j : Fin b=>v (B j.succ)) i) (y j)=0)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+2)) := by
  classical
  let good := fun D=>D∈base
  obtain ⟨σ,ss,⟨head⟩⟩ := act.compactOn_some WL ag ai sp ω v iw iv
  let τ := fun t=>act.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let pc := p.rebase τ ts
  let keep := pc.asPrepared (fun t=>sp (τ t))
  let α := fun t=>act.θ (σ t)
  let X := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
  let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (pc.α t)
  let xR := fun t=>orthogonalResidual (fun j=>W (τ t) (head.block.p j)) (head.block.hp t) (X t)
  let vR := fun t=>orthogonalResidual (fun j=>W (τ t) (keep.p j)) (keep.hp t) (V t)
  let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>xR t) 0
  let vr := fun t=>compactSiteWeight (fun _ : Fin 1=>vR t) 0
  let T := fun j : Fin b=>v (B j.succ)
  let D := joinVectors E T
  let N := joinVectors W0 D
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have NI : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 DI DW
  have hB j : dot (v (B j)) head.val=0 := head.orthogonalPositiveCore B bg bz ba l lp lz j
  have hD j : dot (D j) head.val=0 := Fin.addCases (motive:=fun j=>dot (D j) head.val=0)
    (fun j=>by simpa only [D,joinVectors,Fin.addCases_left] using head.orthE j)
    (fun j=>by simpa only [D,T,joinVectors,Fin.addCases_right] using hB j.succ) j
  have orth (z : Fin (n+7)→R) (zw : ∀ i,dot (W0 i) z=0) (zd : ∀ i,dot (D i) z=0) i :
      dot (N i) z=0 := Fin.addCases (motive:=fun j=>dot (N j) z=0)
    (fun j=>by simpa only [N,joinVectors,Fin.addCases_left] using zw j)
    (fun j=>by simpa only [N,joinVectors,Fin.addCases_right] using zd j) i
  have cap t i j (ne : i≠j) : dot (Z (τ t) (F i)) (Z (τ t) (F j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun eq=>ne (fi eq))
  have d2 : (n+(e+b))+0=n+7 := by omega
  rcases two_prepared_compact_dim_targets d2 N NI
    (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S (fun t=>sp (τ t)) A B F bg fg ba fa fb
    α pc.α (fun t j=>le_of_lt (pc.ap t j)) pc.am head.block keep head.val pc.val y head.weight pc.weight
    (orth _ head.orthW hD) (orth _ p.Wval Dp)
    (fun i j=>orth _ (fun k=>geo.2.2 _ (fg j) _ (yl j) k) (fun k=>Dy k j) i)
    head.mass pc.mass cap head.limW pc.weightL head.limV pc.valL (fun i j=>Lτ _ _ (yl i j))
    with ok|⟨wz,_,_⟩
  · exact ⟨⟨τ,ts,a,b+1,A,B,apos,by omega,ag,bg,ba,fa,fb,α,pc.α,
      (fun t i=>le_of_lt (act.tp _ i)),(fun t i=>le_of_lt (pc.ap _ i)),(fun t=>act.tm _),pc.am,
      (by simpa only [show 2+f-0=f+2 by omega] using ok)⟩⟩
  · let Empty : Fin 0→Fin (n+7)→R := fun u=>Fin.elim0 u
    have xz := any_orthogonal_three_family_full_span_seven (by omega : (e+b)+0=7) W0 D Empty geo.1 DI
      (fun _ _ a=>Fin.elim0 a) DW (fun _ a=>Fin.elim0 a) (fun _ a=>Fin.elim0 a) head.val head.orthW hD
      (fun a=>Fin.elim0 a)
    exfalso
    have m := head.mass
    rw [wz,xz] at m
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
