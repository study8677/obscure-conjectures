import AWGNPhysicalOppositePairCompact
import AWGNCommonPlaneTwoPolarBoundary

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec)
open AwgnBisection (StrictSteps)

/-- A macro balanced against three moving tests whose limits span the
normal space has, along a subsequence, projected limit zero and raw
scores against any finite exterior receiver tending to zero.
Exact spanning of the moving owner plane is not required. -/
theorem triple_reference_compact_zero {n k : Nat}
    (U P Rm Rp Rq : Nat→Fin (n+3)→R) (W Y : Nat→Fin n→Fin (n+3)→R)
    (W0 Y0 : Fin n→Fin (n+3)→R) (g : Nat→Fin n→R) (gL : Fin n→R)
    (a b : Nat→R) (K : R) (own : Fin n→Prop)
    (Rot : FixedOrthogonalMap (n+3)) (e p q : Fin (n+3)→R)
    (rot : ∀ i,Rot.run (W0 i)=basisVec (Fin.castAdd 3 i))
    (eh : ∀ i : Fin n,Rot.run e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (ph : InCommonNormalPlane (Rot.run e) (Rot.run p)) (qh : InCommonNormalPlane (Rot.run e) (Rot.run q))
    (det : 0<dot p p*dot q q-dot p q*dot p q)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (a0 : ∀ t,0≤a t) (al : RealConverges a 0) (b0 : ∀ t,0≤b t)
    (own0 : ∀ t i,own i→dot (W t i) (P t)=0)
    (gp : ∀ t i,¬own i→0<g t i)
    (gl : ∀ i,¬own i→RealConverges (fun t=>g t i) (gL i))
    (bl : ∀ i,¬own i→RealConverges (fun t=>b t/g t i) 0)
    (YL : ∀ i,¬own i→∀ j,RealConverges (fun t=>g t i*Y t i j) (Y0 i j))
    (cap : ∀ t i,¬own i→dot (U t) (Y t i)≤K)
    (err : ∀ t i,¬own i→realAbs (dot (U t) (Y t i)-dot (P t) (Y t i))≤a t*(K-dot (U t) (Y t i)))
    (axis : ∀ t i,¬own i→realAbs (dot (W t i) (P t))≤b t*(K-dot (U t) (Y t i)))
    (rL : ∀ j,RealConverges (fun t=>Rm t j) (e j))
    (pL : ∀ j,RealConverges (fun t=>Rp t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>Rq t j) (q j))
    (rz : ∀ t,dot (Rm t) (P t)=0) (pz : ∀ t,dot (Rp t) (P t)=0) (qz : ∀ t,dot (Rq t) (P t)=0)
    (F : Nat→Fin k→Fin (n+3)→R) (f : Fin k→Fin (n+3)→R)
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (fc : ∀ t i,dot (U t) (F t i)≤K)
    (fe : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤a t*(K-dot (U t) (F t i))) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ (∀ j,RealConverges (fun t=>P (σ t) j) 0) ∧
      ∀ i,RealConverges (fun t=>dot (U (σ t)) (F (σ t) i)) 0 := by
  obtain ⟨σ,ss,L,v,hL,wl,vl,mass,plane⟩ := opposite_owner_macro_compact_plane U P Rm W Y W0 Y0 g gL
    a b K own Rot e rot WL al b0 own0 gp gl bl YL cap err axis rL rz
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
  have Ls (x : Nat→R) (l : R) (h : RealConverges x l) := limit_along_strict_steps x l h σ ss
  have orth (X : Nat→Fin (n+3)→R) (x : Fin (n+3)→R)
      (hL : ∀ j,RealConverges (fun t=>X t j) (x j)) (z : ∀ t,dot (X t) (P t)=0) : dot x v=0 := by
    have H := limit_dot _ _ _ _ (fun j=>Ls _ _ (hL j)) vl
    have Z : (fun t=>dot (X (σ t)) (fun j=>w t*P (σ t) j))=(fun _=>0) := by
      funext t
      rw [dot_scale_right_real,z,AwgnFieldToolkit.mul_zero]
    rw [Z] at H
    exact limit_unique _ _ _ H (limit_const 0)
  have po : dot (Rot.run p) (Rot.run v)=0 := (Rot.dot_preserve p v).trans (orth Rp p pL pz)
  have qo : dot (Rot.run q) (Rot.run v)=0 := (Rot.dot_preserve q v).trans (orth Rq q qL qz)
  let r := fun j=> -((1:R)*Rot.run p j+1*Rot.run q j)
  have ro : dot r (Rot.run v)≤0 := by
    have E : r=(fun j=>(-1:R)*Rot.run p j+(-1:R)*Rot.run q j) := by funext j;dsimp [r];grind only
    rw [E,dot_comm (fun j=>_),AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real,
      dot_comm (Rot.run v) (Rot.run p),dot_comm (Rot.run v) (Rot.run q),po,qo]
    grind only
  have hZ := common_plane_interior_polar_receiver_zero (Rot.run e) (Rot.run p) (Rot.run q) r (Rot.run v)
    eh (by rwa [Rot.dot_preserve]) ph qh plane (by simpa only [Rot.dot_preserve] using det)
    1 1 (by grind only) (by grind only) (fun _=>rfl)
    (by rw [po];exact AwgnFieldToolkit.le_refl) (by rw [qo];exact AwgnFieldToolkit.le_refl) ro
  have V : v=(fun _=>0) := by
    apply orthogonal_map_injective Rot
    rwa [fixed_orthogonal_map_zero]
  rw [V] at mass vl
  have one : L=1 := by
    have C : coordSize (fun _ : Fin (n+3)=> (0:R))=0 := by
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rwa [C,AwgnFieldToolkit.add_zero] at mass
  rw [one] at wl
  have p0 j : RealConverges (fun t=>P (σ t) j) 0 := by
    have H := recovery_limit_when_weight_positive _ _ _ _ (show (0:R)<1 by grind only) wl (vl j)
    rwa [show (0:R)/1=0 by grind only] at H
  refine ⟨σ,ss,p0,fun i=>?_⟩
  have D := limit_dot _ _ _ _ p0 (fun j=>Ls _ _ (fL i j))
  rw [dot_comm,AwgnFieldProjection.dot_zero_right] at D
  exact raw_score_limit_of_projected K 0 (Ls _ _ al) (limit_const 0) (fun t=>a0 (σ t))
    (fun _=>AwgnFieldToolkit.le_refl) (fun t=>fc (σ t) i) D (fun t=>by rw [AwgnFieldToolkit.add_zero];exact fe (σ t) i)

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
