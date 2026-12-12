import AWGNOppositePairRayRetune
import AWGNExternalOwnerDeficitSum

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem convergence_of_difference_by_absolute_envelope
    (U V B : Nat→R) (u : RealConverges U 0) (b : RealConverges B 0)
    (E : ∀ t,realAbs (U t-V t)≤B t) : RealConverges V 0 := by
  have H := nonnegative_squeeze_zero (fun t=>realAbs (U t-V t)) B b
    (fun t=>by have G:=realAbs_bounds (U t-V t);grind only) E
  have K := limit_sub _ _ _ _ u (limit_from_real_abs_zero _ H)
  have F : (fun t=>U t-(U t-V t))=V := funext (fun t=>by grind only)
  rwa [F,show (0:R)-0=0 by grind only] at K

set_option maxHeartbeats 1700000 in
/-- Common-companion feedback closes the moving-ray score system once
the physical row bounds have been proved. No bound on the ray
amplitude is assumed, nor any comparison between the inverse scales. -/
theorem companion_moving_ray_score_closure {d k : Nat}
    (P E Y : Nat→Fin d→R) (F : Nat→Fin k→Fin d→R)
    (x y : Fin d→R) (f : Fin k→Fin d→R)
    (amp u β h a b e : Nat→R) (V U : Nat→R) (Q : Fin k→Nat→R) (K : R)
    (ray : ∀ t j,P t j=amp t*E t j)
    (eL : ∀ j,RealConverges (fun t=>E t j) (x j))
    (yL : ∀ j,RealConverges (fun t=>Y t j) (y j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (pos : 0<dot x y)
    (VC : RelativeScoreTail V (fun _=>0) K)
    (uc : ∀ t,U t≤K) (up : ∀ t,0≤u t) (ul : RealConverges u 0)
    (bp : ∀ t,0≤β t) (hp : ∀ t,0≤h t) (hl : RealConverges h 0)
    (marginal : ∀ t,β t*(K-U t)≤K-V t) (density : ∀ t,u t≤h t*β t)
    (aL : RealConverges a 0) (bL : RealConverges b 0) (errL : RealConverges e 0)
    (normalizedErr : ∀ t,realAbs (u t*U t-dot (P t) (Y t))≤
        a t*(u t*(K-U t))+b t*(K-V t)+e t)
    (finite : ∀ i,∃ a b c : Nat→R,(∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ (∀ t,0≤c t) ∧
      RealConverges a 0 ∧ RealConverges b 0 ∧ RealConverges c 0 ∧
      (∀ t,Q i t≤K) ∧
      ∀ t,realAbs (Q i t-dot (P t) (F t i))≤a t*(K-Q i t)+b t+c t*(K-V t)) :
    RealConverges V 0 ∧ RealConverges amp 0 ∧
      (∀ j,RealConverges (fun t=>P t j) 0) ∧ ∀ i,RealConverges (Q i) 0 := by
  have VL := relative_score_tail_limit VC (limit_const 0)
  have nL := bounded_companion_scaled_entry V U u β h VL uc up ul bp hp hl marginal density
  have vD := limit_sub _ _ _ _ (limit_const K) VL
  have uD := limit_sub _ _ _ _ (limit_mul _ _ _ _ ul (limit_const K)) nL
  have Eq : (fun t=>u t*K-u t*U t)=(fun t=>u t*(K-U t)) := funext (fun t=>by grind only)
  rw [Eq,AwgnFieldToolkit.zero_mul,show (0:R)-0=0 by grind only] at uD
  have A := limit_mul _ _ _ _ aL uD
  have B := limit_mul _ _ _ _ bL vD
  rw [AwgnFieldToolkit.zero_mul] at A B
  have C := limit_add _ _ _ _ (limit_add _ _ _ _ A B) errL
  simp only [AwgnFieldToolkit.zero_add] at C
  have score := convergence_of_difference_by_absolute_envelope _ _ _ nL C normalizedErr
  obtain ⟨al,pl⟩ := moving_ray_zero_amplitude P Y amp x y E ray eL yL pos score
  refine ⟨VL,al,pl,fun i=>?_⟩
  obtain ⟨aa,bb,cc,aa0,bb0,cc0,aaL,bbL,ccL,cap,err⟩ := finite i
  have Rr := relative_tail_with_controlled_companion VL VC.1 _ _ aa bb cc cap aa0 bb0 cc0 aaL bbL ccL err
  apply relative_score_tail_limit Rr
  have H := limit_dot _ _ _ _ pl (fL i)
  have Fz : dot (fun _ : Fin d=>(0:R)) (f i)=0 := by
    rw [AwgnFieldProjection.dot_comm,AwgnFieldProjection.dot_zero_right]
  rwa [Fz] at H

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
