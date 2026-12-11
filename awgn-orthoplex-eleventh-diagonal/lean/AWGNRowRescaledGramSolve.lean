import AWGNMultiscaleRowBudget
import AWGNWeightedSiteProfileLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_scale)
open AwgnFieldToolkit (mul_pos mul_nonneg mul_le_mul_of_nonneg_left div_mul_cancel)

set_option maxHeartbeats 950000 in
/-- If a Gram correction is small only after a diagonal change of scale,
its solution still inherits the full pointwise scale of the forcing.
The ratios may be arbitrarily large before rescaling. -/
theorem row_rescaled_gram_solve_preserves_profile {n : Nat}
    (N z b : Fin n→R) (H : Fin n→Fin n→R) (c h : R)
    (Np : ∀ i,0<N i) (c0 : 0≤c) (h0 : 0≤h)
    (small : c*(n:R)≤1/2)
    (Hc : ∀ i j,realAbs (H i j)*N j≤c*N i)
    (bc : ∀ i,realAbs (b i)≤h*N i)
    (sys : ∀ i,z i=b i+finSum (fun j=>H i j*z j)) :
    ∀ i,realAbs (z i)≤2*h*N i := by
  let cap := fun i=>(1:R)/N i
  let z' := fun i=>cap i*z i
  let b' := fun i=>cap i*b i
  let H' := fun i j=>cap i*H i j*N j
  have ratio i : cap i*N i=1 := div_mul_cancel (by have H:=Np i;grind only)
  have cp i : 0<cap i := inverse_positive_of_positive _ (Np i)
  have cn i : 0≤cap i := AwgnFieldToolkit.le_of_lt (cp i)
  have nn i : 0≤N i := AwgnFieldToolkit.le_of_lt (Np i)
  have absMulRight (x v : R) (v0 : 0≤v) : realAbs (x*v)=v*realAbs x := by
    rw [show x*v=v*x by grind only,site_abs_mul_nonnegative _ _ v0]
  have HH i j : realAbs (H' i j)≤c*(1:R)*1 := by
    unfold H'
    rw [absMulRight _ _ (nn j),site_abs_mul_nonnegative _ _ (cn i)]
    have P := mul_le_mul_of_nonneg_left (Hc i j) (cn i)
    have E := ratio i
    grind only
  have bb i : realAbs (b' i)≤h*(1:R) := by
    unfold b'
    rw [site_abs_mul_nonnegative _ _ (cn i)]
    have P := mul_le_mul_of_nonneg_left (bc i) (cn i)
    have E := ratio i
    grind only
  have ss : c*finSum (fun _ : Fin n=>(1:R)*1)≤1/2 := by
    rw [finSum_const_real]
    grind only
  have sy i : z' i=b' i+finSum (fun j=>H' i j*z' j) := by
    have Eq : (fun j=>H' i j*z' j)=(fun j=>cap i*(H i j*z j)) := by
      funext j
      have E := ratio j
      dsimp [H',z']
      grind only
    rw [Eq,finSum_scale]
    have E := sys i
    dsimp [z',b']
    grind only
  intro i
  have E := multiscale_solve_preserves_profile (fun _=>1) z' b' H' c h c0 h0 (fun _=>by grind only)
    ss HH bb sy i
  change realAbs (cap i*z i)≤2*h*1 at E
  rw [site_abs_mul_nonnegative _ _ (cn i)] at E
  have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_right E (nn i)
  have H := ratio i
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
