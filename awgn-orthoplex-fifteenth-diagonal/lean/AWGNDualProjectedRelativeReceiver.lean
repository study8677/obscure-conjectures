import AWGNThreeBlockReceiverCorrection
import AWGNThreeBlockRescaledSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 2200000 in
/-- Transfer the corrected projected score to a relative raw score error.
The only solver hypothesis concerns the heavy RHS. The unrelated free
forcing has its own absolute bound. -/
theorem dual_projected_relative_receiver_bound {a b ra rb rf d : Nat}
    (W : Fin ((ra+rb)+rf)→Fin d→R) (wh : CoordinateIndependent W)
    (A : Fin a→Fin d→R) (B : Fin b→Fin d→R) (θ α : Fin a→R) (γ β : Fin b→R)
    (oa : Fin ra→Fin a) (ob : Fin rb→Fin b) (X Z : Fin d→R)
    (bH bF : Fin ((ra+rb)+rf)→R)
    (split : ∀ i,dot (W i) X=bH i+bF i)
    (K s lam mu pA pB k MA MB MF eA eB eT M Mfree c : R)
    (lam0 : 0≤lam) (mu0 : 0≤mu) (s0 : 0≤s) (_k0 : 0≤k) (_MF0 : 0≤MF)
    (pA0 : 0≤pA) (pB0 : 0≤pB) (eA0 : 0≤eA) (eB0 : 0≤eB)
    (c0 : 0≤c) (eT0 : 0≤eT) (_Mfree0 : 0≤Mfree)
    (αp : ∀ i,0<α i) (αm : finSum α=1) (βp : ∀ i,0<β i) (βm : finSum β=1)
    (sum : finSum θ+finSum γ=1)
    (Aupper : ∀ i,dot (A i) Z≤K) (Bupper : ∀ i,dot (B i) Z≤K)
    (Aax : ∀ i,realAbs (dot Z (W (triA i)))≤s*(K-dot (A (oa i)) Z))
    (Bax : ∀ i,realAbs (dot Z (W (triB i)))≤s*(K-dot (B (ob i)) Z))
    (freeAx : ∀ i,realAbs (dot Z (W (triF i)))≤Mfree)
    (normAx : ∀ i,realAbs (dot Z (W i))≤M)
    (small : c*(((ra+rb)+rf:Nat):R)≤1/2) (gc : ∀ i j,realAbs (axisDefect W i j)≤c)
    (free : ∀ i,realAbs (bF i)≤eT)
    (heavySolve : ∀ x : Fin ((ra+rb)+rf)→R,
      (∀ i,x i=bH i+finSum (fun j=>axisDefect W i j*x j)) →
      (∀ i,realAbs (x (triA i))≤2*k*(MA/α (oa i))) ∧
      (∀ i,realAbs (x (triB i))≤2*k*(MB/β (ob i))) ∧
      (∀ i,realAbs (x (triF i))≤2*k*MF))
    (rateA : ∀ i,2*k*MA*s≤lam*eA*(α i*α i))
    (rateB : ∀ i,2*k*MB*s≤mu*eB*(β i*β i))
    (domA : ∀ i,lam*α i≤2*θ i) (domB : ∀ i,mu*β i≤2*γ i)
    (own : realAbs ((dot (coordinates A θ) Z+dot (coordinates B γ) Z)-dot X Z)≤
      pA*lam*(K-dot (coordinates A α) Z)+pB*mu*(K-dot (coordinates B β) Z)) :
    realAbs ((dot (coordinates A θ) Z+dot (coordinates B γ) Z)-dot (orthogonalResidual W wh X) (orthogonalResidual W wh Z))≤
      2*((ra:R)*eA+(rb:R)*eB+pA+pB)*
        (K-(dot (coordinates A θ) Z+dot (coordinates B γ) Z))+
      (rf:R)*(2*k*MF*Mfree)+(((ra+rb)+rf:Nat):R)*2*eT*M := by
  obtain ⟨xH,xF,xx,xHs,xFs⟩ :=
    physical_gram_forcing_split W wh X bH bF split eT c eT0 c0 small gc free
  obtain ⟨AH,BH,FH⟩ := heavySolve xH xHs
  have Acoef i : realAbs (xH (triA i))*s≤lam*eA*α (oa i) := by
    have Q := mul_le_mul_of_nonneg_right (AH i) s0
    have α0 := αp (oa i)
    have D := AwgnFieldToolkit.div_mul_cancel (a:=MA) (show α (oa i)≠0 by grind only)
    have H := rateA (oa i)
    apply positive_scale_le_cancel α0
    calc
      _≤α (oa i)*(2*k*(MA/α (oa i))*s) := mul_le_mul_of_nonneg_left Q (le_of_lt α0)
      _=2*k*MA*s := by grind only
      _≤lam*eA*(α (oa i)*α (oa i)) := H
      _=_ := by grind only
  have Bcoef i : realAbs (xH (triB i))*s≤mu*eB*β (ob i) := by
    have Q := mul_le_mul_of_nonneg_right (BH i) s0
    have β0 := βp (ob i)
    have D := AwgnFieldToolkit.div_mul_cancel (a:=MB) (show β (ob i)≠0 by grind only)
    have H := rateB (ob i)
    apply positive_scale_le_cancel β0
    calc
      _≤β (ob i)*(2*k*(MB/β (ob i))*s) := mul_le_mul_of_nonneg_left Q (le_of_lt β0)
      _=2*k*MB*s := by grind only
      _≤mu*eB*(β (ob i)*β (ob i)) := H
      _=_ := by grind only
  have Fcoef i : realAbs (xH (triF i)*dot Z (W (triF i)))≤2*k*MF*Mfree :=
    abs_product_of_caps _ _ _ _ (FH i) (freeAx i)
  have corr := three_block_receiver_correction W wh A B X Z oa ob α β xH xF xx
    K s lam mu eA eB (2*k*MF*Mfree) eT M lam0 mu0 eA0 eB0 αp αm βp βm Aupper Bupper Aax Bax
    Acoef Bcoef Fcoef xFs normAx
  let U := dot (coordinates A θ) Z+dot (coordinates B γ) Z
  let DA := K-dot (coordinates A α) Z
  let DB := K-dot (coordinates B β) Z
  have DA0 : 0≤DA := by
    have H := centroid_dot_cap A α Z K αm (fun i=>le_of_lt (αp i)) Aupper
    dsimp [DA];grind only
  have DB0 : 0≤DB := by
    have H := centroid_dot_cap B β Z K βm (fun i=>le_of_lt (βp i)) Bupper
    dsimp [DB];grind only
  have m := dominant_convex_deficit_charge A B Z α θ β γ K lam mu 2
    (by grind only) lam0 mu0 αm βm sum Aupper Bupper domA domB
  change lam*DA+mu*DB≤2*(K-U) at m
  have cross0 := mul_nonneg lam0 DA0
  have cross1 := mul_nonneg mu0 DB0
  have extra0 := mul_nonneg (mul_nonneg (nat_real_nonnegative ra) eA0) cross1
  have extra1 := mul_nonneg (mul_nonneg (nat_real_nonnegative rb) eB0) cross0
  have extra2 := mul_nonneg pA0 cross1
  have extra3 := mul_nonneg pB0 cross0
  let cost := (ra:R)*eA+(rb:R)*eB+pA+pB
  have m0 : 0≤cost := by
    have H := mul_nonneg (nat_real_nonnegative ra) eA0
    have J := mul_nonneg (nat_real_nonnegative rb) eB0
    dsimp [cost]
    grind only
  have J := mul_le_mul_of_nonneg_left m m0
  have triangle (u v w a b : R) (H : realAbs (u-v)≤a) (J : realAbs (v-w)≤b) : realAbs (u-w)≤a+b := by
    have X := realAbs_bounds (u-v)
    have Y := realAbs_bounds (v-w)
    unfold realAbs
    split <;> grind only
  have H := triangle _ _ _ _ _ own corr
  change realAbs (U-dot (orthogonalResidual W wh X) (orthogonalResidual W wh Z))≤pA*lam*DA+pB*mu*DB+
    ((ra:R)*lam*eA*DA+(rb:R)*mu*eB*DB+(rf:R)*(2*k*MF*Mfree)+(((ra+rb)+rf:Nat):R)*2*eT*M) at H
  change realAbs (U-dot (orthogonalResidual W wh X) (orthogonalResidual W wh Z))≤2*cost*(K-U)+(rf:R)*(2*k*MF*Mfree)+(((ra+rb)+rf:Nat):R)*2*eT*M
  dsimp [cost] at *
  grind only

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
