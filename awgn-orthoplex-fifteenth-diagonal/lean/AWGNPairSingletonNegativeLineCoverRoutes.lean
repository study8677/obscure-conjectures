import AWGNFixedPairSingletonMergeReady
import AWGNProbedNegativeLineTargetRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14000000 in
theorem fixed_pair_singleton_negative_line_cover_routes {m n f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D E : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D) (eg : good E)
    (ai : Function.Injective A) (da : ∀ i,D≠A i)
    (ba : ∀ i j,B i≠A j) (bd : ∀ i,B i≠D)
    (ea : ∀ i,E≠A i) (ed : E≠D)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (bz : ∀ i,ω (B i)=0) (dz : ω D=0) (ez : ω E=0)
    (pa : PairCoveringCompactOnFour W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (cA : R) (cp : 0<cA) (opp : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (la : Fin 2→R) (lap : ∀ i,0<la i) (laz : coordinates (fun j=>v (B j)) la=(fun _=>0))
    (wa : pa.weight=0) (wb : 0<pb.weight)
    (r : R) (rp : 0<r) (bv : R) (bv0 : bv≤0) (bvE : pb.val=(fun j=>bv*v E j))
    (pv : ∀ j,pa.val j= -(r*v D j))
    (ep : 0<dot (v (A 0)) (v (A 0))) (qp : 0<dot (v D) (v D)) (eq : dot (v (A 0)) (v D)=0)
    (span : ∀ y : Fin (n+4)→R,(∀ i,dot (W0 i) y=0)→dot (v (A 0)) y=0→dot (v D) y=0→
      (∀ j,dot (v (B j)) y=0)→dot (v E) y≤0→∃ c:R,c≤0 ∧ y=(fun j=>c*v E j))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j)
    (fb : ∀ i j,F i≠B j) (fi : Function.Injective F) (fd : ∀ i,F i≠D)
    (coefF : Fin f→R) (fn : ∀ i,coefF i≤0)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (coefF i*v E j))
    (Epos : 0<dot (v E) (v E)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    ∃ σ : Nat→Nat, StrictSteps σ ∧ ∃ γ : Nat→Fin 3→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (HasTargetDotEdges (f+2) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (appendReservedOwner A D i)) (γ t))
        (Fin.cases (coordinates (fun i=>Z (σ t) (B i)) (pb.α (σ t))) (fun i=>Z (σ t) (F i)))) ∨
      ∃ r : Nat,∃ p : Fin r→Fin n,∃ hp : ∀ t,CoordinateIndependent (fun i=>W (σ t) (p i)),
      ∃ c : R,c<0 ∧
        (let P := fun t=>orthogonalResidual (fun i=>W (σ t) (p i)) (hp t)
          (coordinates (fun i=>Z (σ t) (appendReservedOwner A D i)) (γ t))
         (RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0) 0) ∧
         (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*P t j) (c*v E j))) ∧
        (∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W (σ t) (pb.p i)) (pb.h (σ t))
          (coordinates (fun i=>Z (σ t) (B i)) (pb.α (σ t))) j) 0) ∧
        (∀ i j,RealConverges (fun t=>Z (σ t) (F i) j) 0)) := by
  intro inv invL vL
  obtain ⟨J,θ,pθ,mθ,rate,probe⟩ := fixed_divergent_pair_singleton_merge_ready W W0 WL Z o good s K H Q S G
    K0 sp fr A D ag dg ai da v ω dz pa cA cp opp wa r rp pv ep qp eq invL vL
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let L := fun (X : Nat→R) (a : R) (h : RealConverges X a)=>limit_along_strict_steps X a h τ ts
  let A' := appendReservedOwner A D
  let Ref : Fin 2→Fin (n+4)→R := Fin.cases (v (A 1)) (fun _ : Fin 1=>v D)
  have Ag i : good (A' i) := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>good (A' i))
    (fun i=>by simpa only [A',append_reserved_owner_left] using ag i)
    (fun i=>by simpa only [A',append_reserved_owner_right] using dg) i
  have dis C (ca : ∀ i,C≠A i) (cd : C≠D) j : C≠A' j :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun j=>C≠A' j) (fun i=>by simpa only [A',append_reserved_owner_left] using ca i)
      (fun i=>by simpa only [A',append_reserved_owner_right] using cd) j
  have span' x (wx : ∀ i,dot (W0 i) x=0) (px : ∀ i,dot (Ref i) x=0) (bx : ∀ i,dot (v (B i)) x=0) (ex : dot (v E) x≤0) : ∃ c:R,c≤0 ∧ x=(fun j=>c*v E j) := by
    have H : dot (v (A 1)) x=0 := px 0
    rw [show v (A 1)=(fun j=>(-cA)*v (A 0) j) by funext j;rw [opp];grind only,dot_scale_left_real] at H
    have N := AwgnFieldToolkit.div_mul_cancel (a:=1) (show -cA≠0 by grind only)
    have E := congrArg (fun u:R=>u*(1/(-cA))) H
    exact span x wx (by grind only) (px 1) bx ex
  let fτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let pb' := pb.rebase τ ts
  let hw := fτ.2.2.2.2.2.2.2.1
  obtain ⟨nr,p,loc,po,pi,co,_,hp⟩ := selected_union_owner_frame (fun t=>W (τ t)) hw o A'
    (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,out⟩ := probed_merge_bounded_or_divergent_negative_line
    (fun t=>W (τ t)) W0 (fun i j=>L _ _ (WL i j)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G
    (fun t=>sp _) fτ A' Ag (fun i j h=>append_reserved_owner_injective A D ai (fun i=>Ne.symm (da i)) h)
    p loc pi po co hp θ pθ mθ rate Ref B bg (fun i=>dis _ (ba i) (bd i)) v ω bz la lap laz E eg (dis _ ea ed) ez
    span' pb' wb bv bv0 bvE F fg (fun i=>dis _ (fa i) (fd i)) fb fi coefF fn (fun i j=>L _ _ (fL i j)) Epos
    (fun t i=>Fin.cases (motive:=fun i=>dot (Ref i) (orthogonalResidual (W (τ t)) (hw t)
       (coordinates (fun j=>Z (τ t) (A' j)) (θ t)))=0) (probe t).1 (fun _=>(probe t).2) i)
    (fun D h=>L _ _ (invL D h)) (fun D h j=>L _ _ (vL D h j))
  refine ⟨fun t=>τ (σ t),strict_steps_compose_sequences τ σ ts ss,fun t=>θ (σ t),fun t=>pθ _,fun t=>mθ _,?_⟩
  rcases out with done|⟨c,cn,hL,pL,bL,f0,_⟩
  · exact Or.inl done
  · exact Or.inr ⟨nr,p,fun t=>hp (σ t),c,cn,⟨hL,pL⟩,bL,f0⟩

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
