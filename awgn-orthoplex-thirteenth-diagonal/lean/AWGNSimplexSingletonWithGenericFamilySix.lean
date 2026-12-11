import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual
import AWGNSimplexRegularFirstHistoryFive
import AWGNThreeSimplexRankOneDoubleClosedFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 10000000 in
/-- Activate the regular anchor against any divergent centered simplex. -/
theorem divergent_centered_simplex_with_singleton_and_family_six {m n a q f : Nat}
    (arity : Fin q→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i,good (A i)) (dg : good D) (ai : Function.Injective A) (da : ∀ i,D≠A i)
    (B : (i : Fin q)→Fin (arity i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (ba : ∀ i j k,B i j≠A k) (bd : ∀ i j,B i j≠D)
    (bb : ∀ i j,i≠j→∀ x y,B i x≠B j y)
    (v : CentroidBlock m→Fin (n+6)→R) (ω : CentroidBlock m→R)
    (dz : ω D=0) (bz : ∀ i j,ω (B i j)=0)
    (pa : SimplexCompactCovering W W0 Z o good A s K S v id)
    (ra : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pa)
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fa : ∀ i j,F i≠A j) (fd : ∀ i,F i≠D) (fb : ∀ i j b,F i≠B j b)
    (F0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (l : (i : Fin q)→Fin (arity i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (wa : pa.weight=0) (wb : ∀ i,0<(pb i).weight) (vb : ∀ i j,(pb i).val j=0)
    (r : R) (rp : 0<r) (pv : ∀ j,pa.val j= -(r*v D j))
    (ei : CoordinateIndependent (fun i : Fin a=>v (A i.succ)))
    (dp : 0<dot (v D) (v D))
    (orth : ∀ i : Fin a,dot (v (A i.succ)) (v D)=0)
    (span : ∀ y : Fin (n+6)→R,(∀ i,dot (W0 i) y=0)→(∀ i : Fin a,dot (v (A i.succ)) y=0)→
      dot (v D) y=0→(∀ i j,dot (v (B i j)) y=0)→y=(fun _=>0)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    ∃ σ,StrictSteps σ ∧ ∃ θ : Nat→Fin ((a+1)+1)→R,(∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges ((q+f)+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (appendReservedOwner A D i)) (θ t))
        (Fin.addCases (fun i=>coordinates (fun j=>Z (σ t) (B i j)) ((pb i).α (σ t))) (fun i=>Z (σ t) (F i)))) := by
  classical
  intro inv invL vL
  let E := fun i : Fin a=>v (A i.succ)
  let V := fun _ : Fin 1=>v D
  let D' := fun _ : Fin 1=>D
  let C := appendReservedOwner A D
  let ref := joinVectors E V
  have EI : CoordinateIndependent ref :=
    AwgnFieldProjection.independent_orthogonal_join E V ei (one_row_independent_of_positive _ dp) (fun i _=>orth i)
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have wn D (g : good D) i : dot (W0 i) (v D)=0 := geom.2.1 D g _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
    (fun t=>compact_weight_profile_mass _ _) (vL D g) i
  have EW i j : dot (W0 i) (ref j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (ref j)=0)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using wn _ (ag j.succ) i)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_right] using wn _ dg i) j
  have gC i : good (C i) := Fin.addCases (motive:=fun i=>good (C i))
    (fun i=>by simpa only [C,append_reserved_owner_left] using ag i)
    (fun _=>by simpa only [C,append_reserved_owner_right] using dg) i
  have iC : Function.Injective C := append_reserved_owner_injective A D ai (fun i=>Ne.symm (da i))
  have cc : pa.val=(fun j=> -(coordinates V (fun _ : Fin 1=>r) j)) := by
    funext j
    rw [pv]
    unfold coordinates V
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  obtain ⟨act⟩ := physical_simplex_first_regular_activation W W0 geom.1 WL Z o good s K H Q S G fr K0 sp
    A D' ag (fun _=>dg) iC v pa wa ra 0 (fun i : Fin a=>i.succ) (fun _=>r) (fun _=>rp) cc EI EW
    (fun i=>vL D dg) (fun _=>by simpa only [dz] using invL D dg) (fun _=>da)
  let τ := act.σ
  have ts := act.ss
  let recov := fun (Y : Nat→R) (b : R) (h : RealConverges Y b)=>limit_along_strict_steps Y b h τ ts
  let frτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let pτ := fun i=>(pb i).rebase τ ts
  have Bzero i j : RealConverges (fun t=>orthogonalResidual (fun k=>W t ((pb i).p k)) ((pb i).h t)
      (coordinates (fun k=>Z t (B i k)) ((pb i).α t)) j) 0 := by
    have H := recovery_limit_when_weight_positive _ _ _ _ (wb i) ((pb i).weightL) ((pb i).valL j)
    simpa only [id,vb,show (0:R)/(pb i).weight=0 by grind only] using H
  have dis' P (qa : ∀ i,P≠A i) (qd : P≠D) j : P≠C j :=
    Fin.addCases (motive:=fun j=>P≠C j)
      (fun i=>by simpa only [C,append_reserved_owner_left] using qa i)
      (fun _=>by simpa only [C,append_reserved_owner_right] using qd) j
  have kills y yw (yo : ∀ i,dot (ref i) y=0) yb := span y yw
    (fun i=>by simpa only [ref,joinVectors,Fin.addCases_left] using yo (Fin.castAdd 1 i))
    (by simpa only [ref,joinVectors,Fin.addCases_right,V] using yo (Fin.natAdd a (0:Fin 1))) yb
  obtain ⟨σ,ss,out⟩ := simplex_family_with_zero_merge_target_edges_fiveSixResidual arity
    (fun t=>W (τ t)) W0 (fun i j=>recov _ _ (WL i j)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
    K H Q S G (fun t=>sp (τ t)) frτ C gC iC act.θ act.tp act.tm act.rate ref B bg
    (fun i j=>dis' _ (ba i j) (bd i j)) bb v ω bz l lp lz kills pτ (fun i j=>recov _ _ (Bzero i j))
    F fg (fun i=>dis' _ (fa i) (fd i)) fb (fun i j=>recov _ _ (F0 i j)) act.probe
    (fun D h=>recov _ _ (invL D h)) (fun D h j=>recov _ _ (vL D h j))
  exact ⟨(fun t=>τ (σ t)),strict_steps_compose_sequences τ σ ts ss,(fun t=>act.θ (σ t)),
    (fun t i=>le_of_lt (act.tp (σ t) i)),(fun t=>act.tm (σ t)),out⟩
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
