import AWGNPhysicalMergedCompanionCore
import AWGNPairSingletonRatePacket
import AWGNPhysicalDualPairNormalizer
import AWGNHarmonicPairSingletonPhysicalRay
import AWGNRescaledOpposingDeficit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel)

set_option maxHeartbeats 4400000 in
theorem physical_pair_singleton_balance_setup {m n r : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (W0i : CoordinateIndependent W0)
    (Wo : ∀ i,dot (W0 i) (W0 i)=1) (Woo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 2→CentroidBlock m) (T : CentroidBlock m)
    (ag : ∀ i,good (A i)) (tg : good T)
    (p : Fin r→Fin n) (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (α : Nat→Fin 2→R) (αp : ∀ t i,0<α t i) (α1 : ∀ t,finSum (α t)=1)
    (w L : Nat→R) (wp : ∀ t,0<w t) (wL : RealConverges w 0)
    (v : Fin 2→Fin (n+3)→R) (y e : Fin (n+3)→R)
    (cA c : R) (cAp : 0<cA) (cp : 0<c) (aPos : 0<dot (v 0) (v 0)) (yPos : 0<dot y y)
    (oppA : ∀ j,v 1 j= -(cA*v 0 j))
    (EA E : Nat→Fin (n+3)→R)
    (EaL : ∀ j,RealConverges (fun t=>EA t j) (v 0 j))
    (eL : ∀ j,RealConverges (fun t=>E t j) (e j))
    (eN : ∀ t i,dot (W t i) (E t)=0)
    (aN : ∀ i,dot (W0 i) (v 0)=0) (yN : ∀ i,dot (W0 i) y=0) (eN0 : ∀ i,dot (W0 i) e=0)
    (basis : CoordinateIndependent (Fin.cases y (Fin.cases (fun j=>v 0 j/dot (v 0) (v 0))
        (fun _ : Fin 1=>e)))) :
    let hW := frame.2.2.2.2.2.2.2.1
    let X := fun t i=>Z t (A i)
    let Y := fun t=>Z t T
    let N := fun t D=>centroidRawProfile (Z t D)
    let inv := fun t i=>compactSiteWeight (fun _ : Fin 1=>X t i) 0
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>Y t) 0
    let U := fun t=>coordinates (X t) (α t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    let D := fun t=>K-dot (U t) (Y t)
    let PA := fun t=>finSum (fun i=>α t i*N t (A i))
    (∀ j i,RealConverges (fun t=>inv t j*X t j i) (v j i)) →
    (∀ j,RealConverges (fun t=>z t*Y t j) (y j)) →
    RealConverges z 0 →
    (∀ j,RealConverges (fun t=>w t*P t j) (-(c*y j))) →
    (∀ t,dot (EA t) (P t)=0) →
    (∀ t,dot (U t) (Y t)≤K) →
    (∃ a : Nat→R,(∀ t,0≤a t) ∧ RealConverges a 0 ∧
      ∀ t,realAbs (dot (U t) (Y t)-dot (P t) (Y t))≤a t*D t) →
    (∀ t i,N t (A i)≤L t*α t i) →
    RealConverges (fun t=>s t*s t*L t*PA t) 0 →
    ∃ J : Nat,∃ Θ : Nat→Fin 2→R,∃ lam mu amp : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      (∀ t,finSum (Θ t)=lam t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*lam t*α (t+J) i) ∧
      (∀ t j,orthogonalResidual (W (t+J)) (hW (t+J))
        (fun i=>coordinates (X (t+J)) (Θ t) i+mu t*Y (t+J) i) j=amp t*E (t+J) j) ∧
      (∃ I,∀ t,I≤t→0<D (t+J)) ∧
      (∀ i,RealConverges (fun t=>(mu t/lam t)*(s (t+J)*s (t+J)*D (t+J)/(α (t+J) i*α (t+J) i))) 0) ∧
      RealConverges (fun t=>(lam t/mu t)*(s (t+J)*s (t+J)*D (t+J))) 0 ∧
      RealConverges (fun t=>s (t+J)*s (t+J)*s (t+J)*s (t+J)*D (t+J)*(mu t*L (t+J)+lam t*N (t+J) T)) 0 := by
  intro hW X Y N inv z U P D PA vl yl zL pl Ae cap er _NA al
  let vM := fun j=> -(c*y j)
  have mN i : dot (W0 i) vM=0 := by
    have M : vM=(fun j=>(-c)*y j) := funext (fun j=>by dsimp [vM];grind only)
    rw [M,dot_scale_right_real,yN,AwgnFieldToolkit.mul_zero]
  have mn : ∃ j,vM j≠0 := by
    apply Classical.byContradiction
    intro h
    have Y : y=(fun _=>0) := funext (fun j=>by
      have E : vM j=0 := Classical.byContradiction (fun h0=>h ⟨j,h0⟩)
      have V:=div_mul_cancel (a:=1) (show c≠0 by grind only)
      have F := congrArg (fun t:R=>t*(1/c)) E
      dsimp [vM] at F
      grind only)
    rw [Y,AwgnFieldProjection.dot_zero_right] at yPos
    grind only
  obtain ⟨Mfull,invA,srate,u,up,ul,room⟩ := physical_opposite_pair_full_normalizer W W0 WL Z o good s K H Q S G frame
    A ag p hp α αp α1 w wp v vM mn mN cA cAp oppA aPos EA EaL vl pl Ae
  let AF := fun t i=>orthogonalResidual (W t) (hW t) (X t i)
  let SF := fun t=>orthogonalResidual (W t) (hW t) (Y t)
  let a := fun j=>v 0 j/dot (v 0) (v 0)
  have an i : dot (W0 i) a=0 := by
    have A : a=(fun j=>(1/dot (v 0) (v 0))*v 0 j) := funext (fun j=>by dsimp [a];grind only)
    rw [A,dot_scale_right_real,aN,AwgnFieldToolkit.mul_zero]
  have zp t : 0<z t := compact_weight_positive _ _
  have zSF l : RealConverges (fun t=>z t*SF t l) (y l) := by
    have h := (physical_moving_reference_packet W W0 hW W0i WL Y y z yl yN).2 l
    have E : (fun t=>orthogonalResidual (W t) (hW t) (fun j=>z t*Y t j) l)=
        (fun t=>z t*SF t l) := funext (fun t=>by
          have F := congrFun (fixed_frame_residual_scale (W t) (hW t) (Y t) (z t)) l
          exact F)
    rwa [E] at h
  obtain ⟨J,Θ,lam,mu,amp,one,rate,theta,dom,exactRay⟩ := harmonic_pair_singleton_physical_ray W W0 WL Wo Woo
    AF SF E (fun t i j=>by exact orthogonal_residual_spec _ _ _ _) (fun t i=>orthogonal_residual_spec _ _ _ _)
    eN α u w z a y e vM c wp zp up αp α1 room ul zSF eL Mfull an yN eN0 basis cp (fun _=>rfl)
  obtain ⟨err,e0,eL,eB⟩ := er
  have limitD := opposing_macro_deficit_product_limit U P Y w z err K c y wL zL
    (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (zp t)) eL e0 pl yl cap eB
  have s0 := frame.2.1
  have shrinkD := frame.1
  have sL : RealConverges s 0 := by
    apply nonnegative_squeeze_zero s (fun t=>s t*N t T) (shrinkD T tg) s0
    intro t
    have size : 1≤N t T := site_profile_ge_one (fun _ : Fin 1=>Y t) 0
    have K := AwgnFieldToolkit.mul_le_mul_of_nonneg_left size (s0 t)
    grind only
  have a0 t i := le_of_lt (αp t i)
  have αle t : α t 0≤1 := by
    have E := finite_sum_entry_le (α t) (a0 t) (0:Fin 2)
    rwa [α1] at E
  have profile := dual_convex_profile_bounds α (fun t i=>N t (A i)) s
    (fun t i=>site_profile_ge_one (fun _ : Fin 1=>X t i) 0) a0 α1 s0 (fun i=>shrinkD _ (ag i))
  have Ppos t : 0<PA t := by have H:=profile.1 t;grind only
  have Npos t : 0<N t T := by
    have H : 1≤N t T := site_profile_ge_one (fun _ : Fin 1=>Y t) 0
    grind only
  have sh (X : Nat→R) (r : R) (h : RealConverges X r) := convergence_after_common_tail X r h J
  obtain ⟨pos,ra,rs,free⟩ := corrected_pair_singleton_rates
    (fun t=>s (t+J)) (fun t=>w (t+J)) (fun t=>z (t+J)) lam mu (fun t=>D (t+J))
    (fun t=>PA (t+J)) (fun t=>N (t+J) T) (fun t=>L (t+J)) (fun t=>α (t+J)) 0 c (c*dot y y)
    cp (mul_pos cp yPos) (fun t=>s0 _) (fun t=>wp _) (fun t=>zp _) (fun t=>(one t).1) (fun t=>(one t).2.1)
    (fun t=>(one t).2.2) (fun t=>Ppos _) (fun t=>Npos _) (fun t=>αp _) (fun t=>αle _)
    (sh _ _ sL) (sh _ _ wL) (sh _ _ zL) (sh _ _ profile.2.2.2) (sh _ _ (shrinkD T tg))
    (sh _ _ al) (sh _ _ invA) (fun _=>compact_weight_profile_mass _ _) (fun i=>sh _ _ (srate i)) rate (sh _ _ limitD)
  refine ⟨J,Θ,lam,mu,amp,one,theta,dom,fun t j=>?_,pos,ra,rs,free⟩
  rw [orthogonal_residual_add_vectors,weighted_projection_residual_commute,fixed_frame_residual_scale]
  exact exactRay t j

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
