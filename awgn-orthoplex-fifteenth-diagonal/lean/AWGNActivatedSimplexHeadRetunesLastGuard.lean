import AWGNSimplexRegularFirstHistoryFive
import AWGNSecondRetuneFromActualRates
import AWGNProbedSimplexFamilyNegativeLineTargetRoutes
import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual
import AWGNOppositeBalancedMacroRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem activated_simplex_head_retunes_last_guard_six {m n a h k f : Nat} (arity : Fin k→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (E : Fin h→Fin (n+6)→R) (ei : CoordinateIndependent E) (ew : ∀ i j,dot (W0 i) (E j)=0)
    (act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (q : Nat→R) (qp : ∀ t,0<q t)
    (v : CentroidBlock m→Fin (n+6)→R) (ω : CentroidBlock m→R)
    (D : CentroidBlock m) (dg : good D) (da : ∀ j,D≠A j) (dz : ω D=0)
    (dp : 0<dot (v D) (v D)) (de : ∀ i,dot (E i) (v D)=0)
    (c : R) (cp : 0<c)
    (B : (i : Fin k)→Fin (arity i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (ba : ∀ i j a,B i j≠A a) (bd : ∀ i j,B i j≠D) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (bz : ∀ i j,ω (B i j)=0)
    (lb : (i : Fin k)→Fin (arity i+1)→R) (lp : ∀ i j,0<lb i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (lb i)=(fun _=>0))
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j)
    (fd : ∀ i,F i≠D) (fb : ∀ i j b,F i≠B j b)
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      dot (v D) x=0→(∀ i j,dot (v (B i j)) x=0)→x=(fun _=>0)) :
    let τ := fun t=>act.σ (σ t)
    let P := fun t=>coordinates (fun j=>Z (τ t) (A j)) (act.θ (σ t))
    let Wf := fun t=>orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (P t)
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ j,RealConverges (fun t=>q t*Wf t j) (-(c*v D j))) →
    RealConverges (fun t=>q t*inv (τ t) D*(K-dot (P t) (Z (τ t) D))) (-(dot (fun j=> -(c*v D j)) (v D))) →
    (∀ B,good B→RealConverges (fun t=>inv t B) (ω B)) →
    (∀ B,good B→∀ j,RealConverges (fun t=>inv t B*Z t B j) (v B j)) →
    (∀ i j,RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((pb i).p k))
      ((pb i).h (τ t)) (coordinates (fun k=>Z (τ t) (B i k)) ((pb i).α (τ t))) j) 0) →
    (∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) 0) →
    ∃ η,StrictSteps η ∧ ∃ θ : Nat→Fin (a+1)→R,
      (∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges ((k+f)+1) (fun t=>Fin.cases
        (coordinates (fun j=>Z (τ (η t)) (appendReservedOwner A D j)) (θ t))
        (Fin.addCases (fun i=>coordinates (fun j=>Z (τ (η t)) (B i j)) ((pb i).α (τ (η t))))
          (fun i=>Z (τ (η t)) (F i)))) := by
  classical
  intro τ P Wf inv xL defL iw iv bL fL
  let goodD : Fin 1→CentroidBlock m := fun _=>D
  let V : Fin 1→Fin (n+6)→R := fun _=>v D
  let E' := joinVectors E V
  let A' := appendReservedOwner A D
  let x := fun j=> -(c*v D j)
  let γ := fun t=>act.θ (σ t)
  let gg := fun t=>act.g (σ t)
  let Zτ := fun t=>Z (τ t)
  let Wτ := fun t=>W (τ t)
  let sτ := fun t=>s (τ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lσ := fun (X : Nat→R) (d : R) (l : RealConverges X d)=>limit_along_strict_steps X d l σ ss
  let Lτ := fun (X : Nat→R) (d : R) (l : RealConverges X d)=>limit_along_strict_steps X d l τ ts
  let fτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have dw i : dot (W0 i) (v D)=0 := geom.2.1 _ dg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (iv D dg) i
  have EI : CoordinateIndependent E' :=
    AwgnFieldProjection.independent_orthogonal_join E V ei (one_row_independent_of_positive _ dp) (fun i _=>de i)
  have EW i j : dot (W0 i) (E' j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (E' j)=0)
    (fun j=>by simpa only [E',joinVectors,Fin.addCases_left] using ew i j)
    (fun _=>by simpa only [E',joinVectors,Fin.addCases_right,V] using dw i) j
  have ag' j : good (A' j) := Fin.addCases (motive:=fun j=>good (A' j))
    (fun j=>by simpa only [A',append_reserved_owner_left] using ag j)
    (fun j=>by simpa only [A',append_reserved_owner_right] using dg) j
  have ai' : Function.Injective A' := append_reserved_owner_injective _ _ ai (fun j=>Ne.symm (da j))
  have cross' Y (p : ∀ j,Y≠A j) (q : Y≠D) j : Y≠A' j :=
    Fin.addCases (motive:=fun j=>Y≠A' j)
      (fun j=>by simpa only [A',append_reserved_owner_left] using p j)
      (fun j=>by simpa only [A',append_reserved_owner_right] using q) j
  have xn : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro N
    have z : (fun j=>v D j)=(fun _=>0) := by
      funext j
      have E : x j=0 := Classical.byContradiction (fun e=>N ⟨j,e⟩)
      change -(c*v D j)=0 at E
      have q := AwgnFieldToolkit.div_mul_cancel (a:=1) (show c≠0 by grind only)
      have b := congrArg (fun y:R=>y*(1/c)) E
      grind only
    have bad := dp
    rw [show v D=(fun _=>0) from z,AwgnFieldProjection.dot_zero_right] at bad
    grind only
  obtain ⟨j,xj⟩ := xn
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>Wf t j) gg q (x j) xj qp
    (Lσ _ _ (act.small j)) (xL j)
  have anti : x=(fun j=> -(coordinates V (fun _=>c) j)) := by
    funext j;unfold coordinates
    simp only [V,x,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have room i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (act.Cal (σ t) i j/(gg t*γ t j))≤C := by
    obtain ⟨C,C0,N,H⟩ := act.cRoom i j
    exact ⟨C,C0,N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨J,θ,θp,θm,rate,probe⟩ :=
    multistage_regular_exact_retune_from_actual_rates Wτ W0 geom.1 (fun i j=>Lτ _ _ (WL i j))
      E V EI EW Zτ o good A goodD ag' ai' sτ q gg K H Q S G fτ (fun t=>sp (τ t)) (fun t=>act.gp (σ t)) qp gap
      γ (fun t=>act.Cal (σ t)) (fun t=>act.tp (σ t)) (fun t=>act.tm (σ t)) room
      x (fun _=>c) (fun _=> -(dot x (v D))) (fun _=>cp) anti
      (fun i j=>Lσ _ _ (act.cL i j)) (fun _ j=>Lτ _ _ (iv _ dg j))
      (fun _=>by simpa only [dz] using Lτ _ _ (iw _ dg)) xL (fun _=>defL)
      (fun i=>Lσ _ _ (act.sr i)) (fun i j=>Lσ _ _ (act.rate i j))
  let δ := fun t=>t+J
  have ds : StrictSteps δ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let ρ := fun t=>τ (δ t)
  have rs := strict_steps_compose_sequences τ δ ts ds
  let Lρ := fun (Y : Nat→R) (c : R) (l : RealConverges Y c)=>limit_along_strict_steps Y c l ρ rs
  let Lδ := fun (Y : Nat→R) (c : R) (l : RealConverges Y c)=>limit_along_strict_steps Y c l δ ds
  let fρ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ρ rs fr
  let pc := fun i=>(pb i).rebase ρ rs
  have kills (x : Fin (n+6)→R) (vw : ∀ i,dot (W0 i) x=0) (pe : ∀ i,dot (E' i) x=0)
      (vb : ∀ i j,dot (v (B i j)) x=0) := span x vw
    (fun i=>by simpa only [E',joinVectors,Fin.addCases_left] using pe (Fin.castAdd 1 i))
    (by simpa only [E',joinVectors,Fin.addCases_right,V] using pe (Fin.natAdd h (0:Fin 1))) vb
  obtain ⟨ζ,zs,ed⟩ := simplex_family_with_zero_merge_target_edges_fiveSixResidual arity
    (fun t=>W (ρ t)) W0 (fun i j=>Lρ _ _ (WL i j)) (fun t=>Z (ρ t)) o good (fun t=>s (ρ t))
    K H Q S G (fun t=>sp (ρ t)) fρ A' ag' ai' θ θp θm rate E' B bg
    (fun i j=>cross' _ (ba i j) (bd i j)) bb v ω bz lb lp lz kills pc (fun i j=>Lδ _ _ (bL i j))
    F fg (fun i=>cross' _ (fa i) (fd i)) fb (fun i j=>Lδ _ _ (fL i j)) probe
    (fun D h=>Lρ _ _ (iw D h)) (fun D h j=>Lρ _ _ (iv D h j))
  exact ⟨(fun t=>δ (ζ t)),strict_steps_compose_sequences δ ζ ds zs,(fun t=>θ (ζ t)),
    (fun t j=>le_of_lt (θp _ j)),(fun t=>θm _),ed⟩

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
