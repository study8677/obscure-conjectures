import AWGNCoupledNormalizedDeficitRecovery
import AWGNCompanionFullProjectionTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 1900000 in
theorem coupled_physical_deficit_limits {k d : Nat}
    (U P : Nat→Fin d→R) (Z Q : Nat→Fin k→Fin d→R)
    (w : Nat→R) (z : Nat→Fin k→R) (K W : R)
    (p : Fin d→R) (q : Fin k→Fin d→R)
    (wp : ∀ t,0≤w t) (zp : ∀ t i,0≤z t i)
    (wL : RealConverges w W) (zL : ∀ i,RealConverges (fun t=>z t i) 0)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (qL : ∀ i j,RealConverges (fun t=>z t i*Q t i j) (q i j))
    (cap : ∀ t i,dot (U t) (Z t i)≤K)
    (e a : Nat→R) (e0 : ∀ t,0≤e t) (a0 : ∀ t,0≤a t)
    (eL : RealConverges e 0) (aL : RealConverges a 0)
    (err : ∀ t i,realAbs (z t i*(dot (U t) (Z t i)-dot (P t) (Q t i)))≤
      e t*finSum (fun j=>z t j*(K-dot (U t) (Z t j)))+a t) :
    (∀ i,RealConverges (fun t=>w t*z t i*(K-dot (U t) (Z t i))) (-(dot p (q i)))) ∧
    (∀ i,dot p (q i)≤0) := by
  let D := fun t i=>w t*z t i*(K-dot (U t) (Z t i))
  let Y := fun t i=>w t*z t i*(K-dot (P t) (Q t i))
  have d0 t i : 0≤D t i := by
    have I := cap t i
    exact mul_nonneg (mul_nonneg (wp t) (zp t i)) (by grind only)
  have yL i : RealConverges (fun t=>Y t i) (-(dot p (q i))) := by
    have D := limit_dot _ _ _ _ pL (qL i)
    have E : (fun t=>dot (fun j=>w t*P t j) (fun j=>z t i*Q t i j))=
        (fun t=>w t*z t i*dot (P t) (Q t i)) := by
      funext t;rw [dot_scale_left_real,dot_scale_right_real];grind only
    rw [E] at D
    have L := limit_mul _ _ _ _ wL (zL i)
    rw [AwgnFieldToolkit.mul_zero] at L
    have J := limit_sub _ _ _ _ (dual_scale_const_limit _ K L) D
    have F : (fun t=>K*(w t*z t i)-w t*z t i*dot (P t) (Q t i))=(fun t=>Y t i) := by
      funext t;dsimp only [Y];grind only
    rw [F] at J
    simpa only [show (0:R)-dot p (q i)= -(dot p (q i)) by grind only] using J
  have negAbs (x : R) : realAbs (-x)=realAbs x := by
    unfold realAbs;split <;> split <;> grind only
  have ea t i : realAbs (D t i-Y t i)≤e t*finSum (D t)+w t*a t := by
    have E : D t i-Y t i= -(w t*(z t i*(dot (U t) (Z t i)-dot (P t) (Q t i)))) := by
      dsimp [D,Y];grind only
    rw [E,negAbs,site_abs_mul_nonnegative _ _ (wp t)]
    have E0 := mul_le_mul_of_nonneg_left (err t i) (wp t)
    have J : finSum (D t)=w t*finSum (fun j=>z t j*(K-dot (U t) (Z t j))) := by
      have S : D t=(fun j=>w t*(z t j*(K-dot (U t) (Z t j)))) := by
        funext j;dsimp only [D];grind only
      rw [S,AwgnFieldProjection.finSum_scale]
    rw [J]
    exact AwgnFieldToolkit.le_trans E0 (by grind only)
  have a' := limit_mul _ _ _ _ wL aL
  rw [AwgnFieldToolkit.mul_zero] at a'
  have L := (coupled_normalized_deficit_recovery D Y (fun i=> -(dot p (q i))) e (fun t=>w t*a t) d0 e0
      (fun t=>mul_nonneg (wp t) (a0 t)) eL a' yL ea).1
  exact ⟨L,fun i=>by
    by_cases H : dot p (q i)≤0
    · exact H
    · have G : 0<dot p (q i)/2 :=
        (dual_positive_quantities_nonzero _ _ (show 0<dot p (q i) by grind only) (show (0:R)<2 by grind only)).2.2.2
      obtain ⟨N,NH⟩ := L i _ G
      have N0 := (NH N (by omega)).1
      have Dn := d0 N i
      have T := AwgnFieldToolkit.div_mul_cancel (a:=dot p (q i)) (b:=2) (by grind only)
      grind only⟩

set_option maxHeartbeats 800000 in
theorem bounded_normalized_deficit_implies_unit_gap (s z D : Nat→R) (a : R)
    (zp : ∀ t,0<z t) (sZ : RealConverges (fun t=>s t/z t) 0)
    (L : RealConverges (fun t=>z t*D t) a) : RealConverges (fun t=>s t*D t) 0 := by
  have F := limit_mul _ _ _ _ sZ L
  rw [AwgnFieldToolkit.zero_mul] at F
  have E : (fun t=>(s t/z t)*(z t*D t))=(fun t=>s t*D t) := by
    funext t
    have H := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show z t≠0 by have H:=zp t;grind only)
    grind only
  rwa [E] at F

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
