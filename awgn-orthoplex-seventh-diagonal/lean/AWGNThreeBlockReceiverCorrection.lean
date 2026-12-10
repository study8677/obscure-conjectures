import AWGNDualPairReceiverCharge
import AWGNPhysicalGramForcingSplit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 2200000 in
/-- The heavy RHS is charged in its own row scales, while the free
forcing and the free part of the heavy solve enter as absolute errors. -/
theorem three_block_receiver_correction {a b ra rb rf d : Nat}
    (W : Fin ((ra+rb)+rf)→Fin d→R) (wh : CoordinateIndependent W)
    (A : Fin a→Fin d→R) (B : Fin b→Fin d→R) (X Z : Fin d→R)
    (oa : Fin ra→Fin a) (ob : Fin rb→Fin b)
    (α : Fin a→R) (β : Fin b→R)
    (xH xF : Fin ((ra+rb)+rf)→R)
    (split : ∀ i,projectionCoefficients W wh X i=xH i+xF i)
    (K s lam mu eA eB eF eT M : R)
    (lam0 : 0≤lam) (mu0 : 0≤mu) (a0 : 0≤eA) (b0 : 0≤eB)
    (αp : ∀ i,0<α i) (αm : finSum α=1)
    (βp : ∀ i,0<β i) (βm : finSum β=1)
    (Aupper : ∀ i,dot (A i) Z≤K) (Bupper : ∀ i,dot (B i) Z≤K)
    (Aax : ∀ i,realAbs (dot Z (W (triA i)))≤s*(K-dot (A (oa i)) Z))
    (Bax : ∀ i,realAbs (dot Z (W (triB i)))≤s*(K-dot (B (ob i)) Z))
    (Acoef : ∀ i,realAbs (xH (triA i))*s≤lam*eA*α (oa i))
    (Bcoef : ∀ i,realAbs (xH (triB i))*s≤mu*eB*β (ob i))
    (freeH : ∀ i,realAbs (xH (triF i)*dot Z (W (triF i)))≤eF)
    (freeF : ∀ i,realAbs (xF i)≤2*eT)
    (uniform : ∀ i,realAbs (dot Z (W i))≤M) :
    realAbs (dot X Z-dot (orthogonalResidual W wh X) (orthogonalResidual W wh Z))≤
      (ra:R)*lam*eA*(K-dot (coordinates A α) Z)+(rb:R)*mu*eB*(K-dot (coordinates B β) Z)+
        (rf:R)*eF+(((ra+rb)+rf:Nat):R)*2*eT*M := by
  let x := projectionCoefficients W wh X
  let HA := fun i : Fin ra=>xH (triA i)*dot Z (W (triA i))
  let HB := fun i : Fin rb=>xH (triB i)*dot Z (W (triB i))
  let HF := fun i : Fin rf=>xH (triF i)*dot Z (W (triF i))
  have a := one_group_receiver_charge (fun i : Fin ra=>W (triA i)) A Z oa α
    (fun i=>xH (triA i)) K s lam eA lam0 a0 αp αm Aupper Aax Acoef
  have b := one_group_receiver_charge (fun i : Fin rb=>W (triB i)) B Z ob β
    (fun i=>xH (triB i)) K s mu eB mu0 b0 βp βm Bupper Bax Bcoef
  rw [dot_coordinates] at a b
  change realAbs (finSum HA)≤_ at a
  change realAbs (finSum HB)≤_ at b
  have f := abs_sum_of_caps HF (fun _=>eF) freeH
  rw [finSum_const_real] at f
  have T := bounded_receiver_free_forcing_score W Z xF eT M freeF uniform
  rw [dot_coordinates] at T
  have hh : finSum (fun i=>xH i*dot Z (W i))=finSum HA+finSum HB+finSum HF := by
    rw [finSum_three_blocks]
  have exactScore :
      dot X Z-dot (orthogonalResidual W wh X) (orthogonalResidual W wh Z)=
        finSum HA+finSum HB+finSum HF+finSum (fun i=>xF i*dot Z (W i)) := by
    rw [projection_as_pair_score_correction]
    have E : (fun i=>x i*dot Z (W i))=
        (fun i=>xH i*dot Z (W i)+xF i*dot Z (W i)) := by
      funext i
      change (projectionCoefficients W wh X i)*dot Z (W i)=_
      rw [split]
      grind only
    change finSum (fun i=>x i*dot Z (W i))=_
    rw [E,AwgnFieldProjection.finSum_add,hh]
  have abs4 (a b c d A B C D : R) (a0 : realAbs a≤A) (b0 : realAbs b≤B)
      (c0 : realAbs c≤C) (d0 : realAbs d≤D) : realAbs (a+b+c+d)≤A+B+C+D := by
    have x := realAbs_bounds a
    have y := realAbs_bounds b
    have z := realAbs_bounds c
    have t := realAbs_bounds d
    unfold realAbs
    split <;> grind only
  rw [exactScore]
  exact abs4 _ _ _ _ _ _ _ _ a b f T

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
