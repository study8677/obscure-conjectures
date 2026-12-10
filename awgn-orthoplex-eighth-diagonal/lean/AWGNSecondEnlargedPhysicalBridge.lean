import AWGNSecondPhysicalNormalLimits
import AWGNSecondReferencePhysicalLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 1600000 in
theorem prepare_second_weights_in_physical_union {m n r l d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : good B)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (p : Fin r→Fin n) (p' : Fin l→Fin n)
    (hin : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (hin' : ∀ t,CoordinateIndependent (fun i=>W t (p' i)))
    (pi : ∀ i j,p' i=p' j→i=j)
    (covers : ∀ i,∃ j,p i=p' j)
    (α : Nat→Fin 2→R) (α0 : ∀ t i,0<α t i) (αmass : ∀ t,finSum (α t)=1)
    (w : Nat→R) (w0 : ∀ t,0<w t)
    (v : Fin 2→Fin d→R) (q : Fin d→R) (c cA : R)
    (cp : 0<c) (cAp : 0<cA) (op : ∀ j,v 1 j= -(cA*v 0 j))
    (vp : 0<dot (v 0) (v 0)) (qp : 0<dot q q) (perp : dot (v 0) q=0) :
    let u := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let old := fun t i=>orthogonalResidual (fun j=>W t (p j)) (hin t) (Z t (A i))
    let new := fun t D=>orthogonalResidual (fun j=>W t (p' j)) (hin' t) (Z t D)
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>orthogonalResidual (fun j=>W t (p j)) (hin t) (U t)
    let E := fun t j=>u t (A 0)*old t 0 j
    let Gv := fun t j=>u t B*new t B j
    (∀ i j,RealConverges (fun t=>u t (A i)*Z t (A i) j) (v i j)) →
    (∀ j,RealConverges (fun t=>u t B*Z t B j) (q j)) →
    (∀ j,RealConverges (fun t=>w t*P t j) (-(c*q j))) →
    (∀ t,dot (old t 0) (P t)=0) →
    (∀ j,RealConverges (fun t=>E t j) (v 0 j)) ∧ (∀ j,RealConverges (fun t=>Gv t j) (q j)) ∧
    ∃ J : Nat,∃ γ : Nat→Fin 3→R,∃ θ : Nat→Fin 2→R,∃ rW : Nat→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (∀ t i,α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧ (∀ t,0<rW t) ∧
      (∀ t i,γ t (Fin.castAdd 1 i)*(1+rW t)=θ t i) ∧ (∀ t,γ t 2*(1+rW t)=rW t) ∧
      (∀ t,dot (E (t+J)) (coordinates (secondTripleVector (fun i=>new (t+J) (A i)) (new (t+J) B)) (γ t))=0) ∧
      (∀ t,dot (Gv (t+J)) (coordinates (secondTripleVector (fun i=>new (t+J) (A i)) (new (t+J) B)) (γ t))=0) ∧
      RealConverges (fun t=>w (t+J)*rW t/u (t+J) B) c ∧
      (∀ i,RealConverges (fun t=>s (t+J)/(w (t+J)*α (t+J) i)) 0) := by
  classical
  intro u old new U P E Gv aL bL pL bal
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,wi,⟨W0,WL⟩,own0,same0,gc,xc,sm,gs,xs,cap⟩ := frame
  let N := fun t D=>centroidRawProfile (Z t D)
  have S0' i := shr (o i) (og i)
  have gc' t i j : realAbs (axisDefect (W t) i j)≤H*(s t*N t (o i))*(s t*N t (o j)) := by
    have X := gc t i j
    grind only
  have xc' t D (Dg : good D) j : realAbs (dot (Z t D) (W t j))≤Q*(s t*N t (o j))*N t D := by
    have X := xc t D Dg j
    grind only
  have uP t D : 0<u t D := compact_weight_positive _ _
  have uN t D : u t D*N t D=1 := compact_weight_profile_mass _ _
  have uL D : RealConverges (fun t=>u t D*N t D) 1 := by
    have eq : (fun t=>u t D*N t D)=fun _=>1 := funext (fun t=>uN t D)
    rw [eq];exact limit_const 1
  have oldInj : ∀ i j,p i=p j→i=j := independent_pullback_indices_injective (W 0) p (hin 0)
  have oldL i j : RealConverges (fun t=>u t (A i)*old t i j) (v i j) :=
    any_owner_subframe_preserves_normalized_limit W W0 p oldInj hin WL s (fun t i=>N t (o i))
      (fun t=>Z t (A i)) (fun t=>N t (A i)) (fun t=>u t (A i)) H Q (v i) 1 S0'
      (fun t=>AwgnFieldToolkit.le_of_lt (uP t _)) (uL _) (aL i) gc' (fun t=>xc' t _ (ag i)) j
  have newL (D : CentroidBlock m) (Dg : good D) (v : Fin d→R)
      (h : ∀ j,RealConverges (fun t=>u t D*Z t D j) (v j)) (j : Fin d) :
      RealConverges (fun t=>u t D*new t D j) (v j) :=
    any_owner_subframe_preserves_normalized_limit W W0 p' pi hin' WL s (fun t i=>N t (o i))
      (fun t=>Z t D) (fun t=>N t D) (fun t=>u t D) H Q v 1 S0'
      (fun t=>AwgnFieldToolkit.le_of_lt (uP t _)) (uL _) h gc' (fun t=>xc' t _ Dg) j
  have O := physical_owner_orthonormal_limit W W0 WL (fun t i=>N t (o i)) s H S0' gc'
  have indep := independent_subframe_of_orthonormal W0 p' pi O.1 O.2
  have qN := normalized_physical_owner_orthogonality W W0 WL (fun t i=>N t (o i)) s Q S0'
    (fun t=>Z t B) (fun t=>u t B) (fun t=>N t B) q 1 (fun t=>AwgnFieldToolkit.le_of_lt (uP t _)) (uL _) bL
    (fun t=>xc' t _ bg)
  let map := fun i=>Classical.choose (covers i)
  have pm i : p i=p' (map i) := Classical.choose_spec (covers i)
  let P' := fun t=>orthogonalResidual (fun i=>W t (p' i)) (hin' t) (U t)
  have PL j : RealConverges (fun t=>w t*P' t j) (-(c*q j)) := by
    apply enlarged_frame_preserves_compact_macro (fun t i=>W t (p' i)) (fun i=>W0 (p' i)) hin' indep
      (fun t i=>W t (p i)) hin map (fun t i=>congrArg (W t) (pm i)) U w (fun j=> -(c*q j))
      (fun i=>WL (p' i)) pL
    intro i
    have E : (fun j=> -(c*q j))=(fun j=>(-c)*q j) := by funext j;grind only
    rw [E,dot_scale_right_real,qN,AwgnFieldToolkit.mul_zero]
  have pdef t : P t=coordinates (old t) (α t) := by
    unfold P U
    rw [weighted_projection_residual_commute]
  have ptdef t : P' t=coordinates (fun i=>new t (A i)) (α t) := by
    unfold P' U
    rw [weighted_projection_residual_commute]
  have EL j : RealConverges (fun t=>E t j) (v 0 j) := oldL 0 j
  have GL j : RealConverges (fun t=>Gv t j) (q j) := newL B bg q bL j
  refine ⟨EL,GL,?_⟩
  exact second_physical_reference_weights old (fun t i=>new t (A i)) (fun t=>new t B) P P' E Gv α
    w (fun t=>u t B) s (fun t i=>u t (A i)) v q c cA w0 (fun t=>uP t B) (fun t i=>uP t (A i))
    α0 αmass cp cAp op vp qp perp oldL (fun i=>newL _ (ag i) _ (aL i)) (newL B bg q bL)
    pL PL EL GL pdef ptdef (fun t=>by unfold E;rw [dot_scale_left_real,bal,AwgnFieldToolkit.mul_zero])
    (fun i=>by
      have H := shr _ (ag i)
      have E : (fun t=>s t/u t (A i))=(fun t=>s t*N t (A i)) := by
        funext t
        have a : (s t/u t (A i))*u t (A i)=s t := AwgnFieldToolkit.div_mul_cancel (by have J:=uP t (A i);grind only)
        have b := uN t (A i)
        have cc := congrArg (fun x:R=>x*N t (A i)) a
        grind only
      rwa [←E] at H)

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
