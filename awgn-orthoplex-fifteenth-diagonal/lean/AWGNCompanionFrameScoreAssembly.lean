import AWGNCompanionFullProjectionTransfer
import AWGNPhysicalConvexPairRetune

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_le_mul_of_nonneg_left)

noncomputable def companionOwnerCharge {n d : Nat}
    (W : Fin n→Fin d→R) (hW : CoordinateIndependent W) (P Q : Fin d→R) : R :=
  finSum (fun i=>dot P (W i)*projectionCoefficients W hW Q i)

theorem companion_owner_charge_receiver_identity {n d : Nat}
    (W : Fin n→Fin d→R) (hW : CoordinateIndependent W) (P Q : Fin d→R) :
    dot P Q-dot (orthogonalResidual W hW P) Q=companionOwnerCharge W hW P Q := by
  have H := full_projection_score_owner_sum W hW P Q
  have Z := reference_dot_own_projection W hW (orthogonalResidual W hW P) Q
    (fun i=>by rw [dot_comm];exact orthogonal_residual_spec _ _ _ _)
  rw [←Z] at H
  exact H

theorem companion_receiver_error_assembly {K : R} {U P Q V : Nat→R}
    (Rr : RelativeScoreTail U P K) (a b : Nat→R)
    (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t)
    (aL : RealConverges a 0) (bL : RealConverges b 0)
    (Row : ∀ t,realAbs (P t-Q t)≤a t*(K-V t)+b t) :
    ∃ c d e : Nat→R,(∀ t,0≤c t) ∧ (∀ t,0≤d t) ∧ (∀ t,0≤e t) ∧
      RealConverges c 0 ∧ RealConverges d 0 ∧ RealConverges e 0 ∧ (∀ t,U t≤K) ∧
      ∀ t,realAbs (U t-Q t)≤c t*(K-U t)+d t+e t*(K-V t) := by
  obtain ⟨C,c,d,c0,d0,cL,dL,B⟩ := Rr
  have l := limit_add _ _ _ _ dL bL
  rw [AwgnFieldToolkit.zero_add] at l
  refine ⟨c,fun t=>d t+b t,a,c0,fun t=>by have H:=d0 t;have J:=b0 t;grind only,a0,cL,l,aL,C,fun t=>?_⟩
  have A := realAbs_bounds (U t-P t)
  have G := realAbs_bounds (P t-Q t)
  have B := B t
  have H := Row t
  unfold realAbs
  split <;> grind only

theorem normalized_companion_receiver_error {K : R} {U P Q V u : Nat→R}
    (Rr : RelativeScoreTail U P K) (u0 : ∀ t,0≤u t) (uL : RealConverges u 0)
    (a b : Nat→R) (aL : RealConverges a 0) (bL : RealConverges b 0)
    (Row : ∀ t,realAbs (u t*P t-Q t)≤a t*(K-V t)+b t) :
    ∃ c d e : Nat→R, RealConverges c 0 ∧ RealConverges d 0 ∧ RealConverges e 0 ∧
      ∀ t,realAbs (u t*U t-Q t)≤c t*(u t*(K-U t))+d t*(K-V t)+e t := by
  obtain ⟨_,c,g,_,_,cL,gL,Err⟩ := Rr
  have Z := limit_mul _ _ _ _ uL gL
  rw [AwgnFieldToolkit.zero_mul] at Z
  have M := limit_add _ _ _ _ Z bL
  rw [AwgnFieldToolkit.zero_add] at M
  refine ⟨c,a,fun t=>u t*g t+b t,cL,aL,M,fun t=>?_⟩
  have H := mul_le_mul_of_nonneg_left (Err t) (u0 t)
  rw [←site_abs_mul_nonnegative _ _ (u0 t)] at H
  have E : u t*(U t-P t)=u t*U t-u t*P t := by grind only
  rw [E] at H
  have A := realAbs_bounds (u t*U t-u t*P t)
  have B := realAbs_bounds (u t*P t-Q t)
  have T := Row t
  unfold realAbs
  split <;> grind only

set_option maxHeartbeats 2100000 in
theorem companion_frame_score_assembly {n d k : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (Pre Q E B : Nat→Fin d→R) (F : Nat→Fin k→Fin d→R)
    (x y : Fin d→R) (f : Fin k→Fin d→R)
    (amp u β h : Nat→R) (V U : Nat→R) (Rcv : Fin k→Nat→R) (K : R)
    (ray : ∀ t j,orthogonalResidual (W t) (hW t) (Pre t) j=amp t*E t j)
    (eL : ∀ j,RealConverges (fun t=>E t j) (x j))
    (yL : ∀ j,RealConverges (fun t=>u t*B t j) (y j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (pos : 0<dot x y)
    (Z : ∀ t,dot (E t) (orthogonalResidual (W t) (hW t) (Q t))=0)
    (VC : RelativeScoreTail V (fun t=>dot (Pre t) (Q t)) K)
    (UC : RelativeScoreTail U (fun t=>dot (Pre t) (B t)) K)
    (FC : ∀ i,RelativeScoreTail (Rcv i) (fun t=>dot (Pre t) (F t i)) K)
    (up : ∀ t,0≤u t) (ul : RealConverges u 0)
    (bp : ∀ t,0≤β t) (hp : ∀ t,0≤h t) (hl : RealConverges h 0)
    (marginal : ∀ t,β t*(K-U t)≤K-V t) (density : ∀ t,u t≤h t*β t)
    (Vrow : ∃ a b : Nat→R,(∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ RealConverges a 0 ∧ RealConverges b 0 ∧
      ∀ t,realAbs (companionOwnerCharge (W t) (hW t) (Pre t) (Q t))≤a t*(K-V t)+b t)
    (Urow : ∃ a b : Nat→R,RealConverges a 0 ∧ RealConverges b 0 ∧
      ∀ t,realAbs (companionOwnerCharge (W t) (hW t) (Pre t) (fun j=>u t*B t j))≤a t*(K-V t)+b t)
    (Frow : ∀ i,∃ a b : Nat→R,(∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ RealConverges a 0 ∧ RealConverges b 0 ∧
      ∀ t,realAbs (companionOwnerCharge (W t) (hW t) (Pre t) (F t i))≤a t*(K-V t)+b t) :
    RealConverges V 0 ∧ RealConverges amp 0 ∧
      (∀ j,RealConverges (fun t=>orthogonalResidual (W t) (hW t) (Pre t) j) 0) ∧
      ∀ i,RealConverges (Rcv i) 0 := by
  let P := fun t=>orthogonalResidual (W t) (hW t) (Pre t)
  let Y := fun t j=>u t*B t j
  obtain ⟨a,b,a0,b0,aL,bL,vr⟩ := Vrow
  have V0 := relative_score_tail_full_projection W hW Pre Q V K VC a b a0 b0 aL bL vr
  have eq : (fun t=>dot (P t) (orthogonalResidual (W t) (hW t) (Q t)))=(fun _=>0) := by
    funext t
    rw [show P t=(fun j=>amp t*E t j) from funext (ray t),dot_scale_left_real,Z,AwgnFieldToolkit.mul_zero]
  change RelativeScoreTail V (fun t=>dot (P t) (orthogonalResidual (W t) (hW t) (Q t))) K at V0
  rw [eq] at V0
  obtain ⟨c,d,cL,dL,ur⟩ := Urow
  have ur' t : realAbs (u t*dot (Pre t) (B t)-dot (P t) (Y t))≤c t*(K-V t)+d t := by
    have H := ur t
    rw [←companion_owner_charge_receiver_identity] at H
    change realAbs (dot (Pre t) (fun j=>u t*B t j)-dot (P t) (Y t))≤_ at H
    rwa [dot_scale_right_real] at H
  obtain ⟨aa,bb,ee,aaL,bbL,eeL,finalUr⟩ := normalized_companion_receiver_error UC up ul c d cL dL ur'
  apply companion_moving_ray_score_closure P E Y F x y f amp u β h aa bb ee V U Rcv K
    ray eL yL fL pos V0 UC.1 up ul bp hp hl marginal density aaL bbL eeL finalUr
  intro i
  obtain ⟨a,b,a0,b0,aL,bL,h⟩ := Frow i
  apply companion_receiver_error_assembly (FC i) a b a0 b0 aL bL
  intro t
  rw [companion_owner_charge_receiver_identity]
  exact h t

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
