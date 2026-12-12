import AWGNOwnedClippedTargetRows
import AWGNOwnedTargetAbsorption
import AWGNOwnedGramSingleTargetRows

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- Signed receiver correction after rows have been ordered by the two
source blocks, the singleton heavy block, and the finite owners. -/
theorem owned_clipped_three_gram {a u v f : Nat}
    (ρ : Fin u→Fin a) (NA : Fin u→R) (NF : Fin f→R)
    (α DA : Fin a→R)
    (gA hA uA : Fin u→R) (gB hB uB : Fin v→R) (gF hF uF : Fin f→R)
    (θ γ P Q c s l LA L H κ J D EW Rr : R)
    (hθ : 0≤θ) (hγ : 0≤γ) (hs : 0≤s) (hl : 0≤l) (hP : 0≤P) (hc : 0≤c)
    (hLA : 0≤LA) (hκ : 0≤κ) (hH : 0≤H) (hL : 0≤L)
    (α0 : ∀ i,0≤α i) (nA : ∀ i,0≤NA i) (nF : ∀ j,0≤NF j) (dA0 : ∀ i,0≤DA i)
    (control : γ*Q≤c*θ*P)
    (bal : ∀ i,NA i≤LA*α (ρ i))
    (ga : ∀ i,realAbs (gA i)≤P*s*NA i) (ha : ∀ i,realAbs (hA i)≤Q*s*NA i)
    (ufA : ∀ i,realAbs (uA i)≤l*DA (ρ i))
    (gf : ∀ i,realAbs (gF i)≤P*s*NF i) (hf : ∀ i,realAbs (hF i)≤Q*s*NF i)
    (ufF : ∀ i,realAbs (uF i)≤Rr*s*NF i)
    (E : R) (hE : θ*E≤L+γ*H)
    (gb : ∀ j,realAbs (gB j)≤κ*E+J) (hb : ∀ j,realAbs (hB j)≤L*H*l)
    (ufB : ∀ j,realAbs (uB j)≤l*D)
    (hEA : θ*finSum (fun i=>α i*DA i)≤EW) (hEB : γ*D≤EW) :
    realAbs ((finSum (fun i=>(θ*gA i+γ*hA i)*uA i)+finSum (fun j=>(θ*gB j+γ*hB j)*uB j))+
        finSum (fun j=>(θ*gF j+γ*hF j)*uF j))≤
      (((1+c)*P*s*l*((u:R)*LA))+(v:R)*((κ*H+L*H*l)*l))*EW+
        (v:R)*((κ*L+θ*J)*l*D)+((1+c)*θ*P)*Rr*s*s*finSum (fun j=>NF j*NF j) := by
  let Pp := (1+c)*θ*P
  have S : 0≤(1+c)*P := mul_nonneg (by grind) hP
  have PP : 0≤Pp := mul_nonneg (mul_nonneg (by grind) hθ) hP
  have n0 : 0≤(u:R) := by grind
  have v0 : 0≤(v:R) := by grind
  have XP i : realAbs (θ*gA i+γ*hA i)≤Pp*s*NA i :=
    mixed_source_row_absolute _ _ _ _ _ _ _ _ _ hθ hγ hs (nA i) (ga i) (ha i) control
  have YP j : realAbs (θ*gF j+γ*hF j)≤Pp*s*NF j :=
    mixed_source_row_absolute _ _ _ _ _ _ _ _ _ hθ hγ hs (nF j) (gf j) (hf j) control
  have A := owned_source_gram_sum ρ NA (fun i=>θ*gA i+γ*hA i) uA α DA
    (Pp*s) l LA (mul_nonneg PP hs) hl hLA α0 dA0 bal XP ufA
  have AA : realAbs (finSum (fun i=>(θ*gA i+γ*hA i)*uA i))≤
      ((1+c)*P*s*l*((u:R)*LA))*EW := by
    have F : (fun i=>uA i*(θ*gA i+γ*hA i))=(fun i=>(θ*gA i+γ*hA i)*uA i) := by funext i;grind only
    rw [F] at A
    have J := mul_le_mul_of_nonneg_left hEA (mul_nonneg (mul_nonneg (mul_nonneg S hs) hl) (mul_nonneg n0 hLA))
    dsimp [Pp] at A
    exact le_trans A (by grind only)
  have B := owned_clipped_target_rows_absolute gB hB uB θ γ κ E L H l D J hθ hγ hκ hE gb hb ufB
  have BB : realAbs (finSum (fun i=>(θ*gB i+γ*hB i)*uB i))≤
      (v:R)*((κ*H+L*H*l)*l)*EW+(v:R)*((κ*L+θ*J)*l*D) := by
    have M := mul_nonneg hκ hH
    have N := mul_nonneg (mul_nonneg hL hH) hl
    have C := mul_le_mul_of_nonneg_left hEB (mul_nonneg v0 (mul_nonneg (show 0≤κ*H+L*H*l by grind only) hl))
    exact le_trans B (by grind only)
  have F := profile_finite_dot_bound NF (fun i=>θ*gF i+γ*hF i) uF Pp Rr s YP ufF
  have X := realAbs_bounds (finSum (fun i=>(θ*gA i+γ*hA i)*uA i))
  have Y := realAbs_bounds (finSum (fun i=>(θ*gB i+γ*hB i)*uB i))
  have Z := realAbs_bounds (finSum (fun i=>(θ*gF i+γ*hF i)*uF i))
  dsimp [Pp] at F
  exact multiscale_abs_of_box _ _ ⟨by grind only,by grind only⟩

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
