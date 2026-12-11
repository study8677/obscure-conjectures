import AWGNOwnedTargetAbsorption
import AWGNNearIdentity

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_scale finSum_nonneg)
open AwgnFieldToolkit (mul_nonneg le_trans)

/-- Pointwise localized solve on every row of a single heavy target. -/
theorem owned_gram_single_target_rows {a u v f : Nat}
    (ρ : Fin u→Fin a) (NA : Fin u→R) (NB : R) (NF : Fin f→R)
    (α D : Fin a→R)
    (xA : Fin u→R) (xB rhs : Fin v→R) (xF : Fin f→R)
    (BA : Fin v→Fin u→R) (BB : Fin v→Fin v→R) (BF : Fin v→Fin f→R)
    (s g h p LA : R)
    (s0 : 0≤s) (g0 : 0≤g) (h0 : 0≤h) (p0 : 0≤p) (la0 : 0≤LA)
    (nb0 : 0≤NB) (nf0 : ∀ i,0≤NF i) (α0 : ∀ i,0≤α i) (D0 : ∀ i,0≤D i)
    (aBal : ∀ i,NA i≤LA*α (ρ i))
    (small : h*((v:R)*(NB*NB))≤1/2)
    (gA : ∀ i,realAbs (xA i)≤p*NA i) (gF : ∀ i,realAbs (xF i)≤p*NF i)
    (RHS : ∀ j,realAbs (rhs j)≤s*finSum (fun i=>α i*D i))
    (cA : ∀ j i,realAbs (BA j i)≤g*D (ρ i))
    (cB : ∀ j i,realAbs (BB j i)≤h*NB*NB)
    (cF : ∀ j i,realAbs (BF j i)≤h*NB*NF i)
    (eq : ∀ j,xB j=rhs j+finSum (fun i=>BA j i*xA i)+finSum (fun i=>BB j i*xB i)+
      finSum (fun i=>BF j i*xF i)) :
    let E := finSum (fun i=>α i*D i)
    let SF := finSum (fun i=>NF i*NF i)
    ∀ j,realAbs (xB j)≤2*(s+(g*p)*((u:R)*LA))*E+2*h*p*SF*NB := by
  intro E SF
  let n := fun _ : Fin v=>NB
  have e0 : 0≤E := finSum_nonneg _ (fun i=>mul_nonneg (α0 i) (D0 i))
  have LA' : 0≤(u:R)*LA := mul_nonneg (show (0:R)≤(u:R) by grind) la0
  let U := s+(g*p)*((u:R)*LA)
  have U0 : 0≤U := by
    dsimp [U]
    have H := mul_nonneg (mul_nonneg g0 p0) LA'
    grind only
  have RA (j : Fin v) := owned_source_gram_sum ρ NA xA (BA j) α D p g LA
    p0 g0 la0 α0 D0 aBal gA (cA j)
  have RB (j : Fin v) : realAbs (finSum (fun i=>BB j i*xB i))≤
      h*NB*weightedMagnitude n xB := by
    have H := multiscale_target_dot_budget n xB (BB j) _ (h*NB) (mul_nonneg h0 nb0) (cB j)
      AwgnFieldToolkit.le_refl
    have F : (fun i=>BB j i*xB i)=(fun i=>xB i*BB j i) := by funext i;grind only
    rwa [F]
  have RF (j : Fin v) : realAbs (finSum (fun i=>BF j i*xF i))≤(h*p*SF)*NB := by
    have Q := abs_sum_of_caps (fun i=>BF j i*xF i) (fun i=>(h*p*NB)*(NF i*NF i))
      (fun i=>by
        have T := abs_product_of_caps (BF j i) (xF i) (h*NB*NF i) (p*NF i) (cF j i) (gF i)
        have FE : (h*NB*NF i)*(p*NF i)=(h*p*NB)*(NF i*NF i) := by grind only
        rwa [FE] at T)
    rw [finSum_scale] at Q
    dsimp [SF]
    grind only
  have hrow (j : Fin v) : realAbs (xB j)≤U*E+(h*p*SF)*NB+h*NB*weightedMagnitude n xB := by
    apply multiscale_abs_of_box
    rw [eq j]
    have P := realAbs_bounds (rhs j)
    have A := realAbs_bounds (finSum (fun i=>BA j i*xA i))
    have B := realAbs_bounds (finSum (fun i=>BB j i*xB i))
    have F := realAbs_bounds (finSum (fun i=>BF j i*xF i))
    have Q := RHS j
    change realAbs (rhs j)≤s*E at Q
    have Rj := RA j
    change realAbs (finSum (fun i=>BA j i*xA i))≤(g*p)*((u:R)*LA)*E at Rj
    have Rb := RB j
    have Rf := RF j
    dsimp [U]
    constructor <;> grind only
  let a := U*E+(h*p*SF)*NB
  have s' : h*finSum (fun j=>n j*n j)≤1/2 := by
    change h*finSum (fun _ : Fin v=>NB*NB)≤1/2
    rwa [finSum_constant]
  have Z := multiscale_block_row_absorption n xB (fun _=>a) h (fun _=>nb0) s' hrow
  have Z' : weightedMagnitude n xB≤2*((v:R)*(NB*a)) := by
    change weightedMagnitude n xB≤2*finSum (fun _ : Fin v=>NB*a) at Z
    rwa [finSum_constant] at Z
  have a0 : 0≤a := by
    have S := finSum_nonneg (fun i=>NF i*NF i) (fun i=>mul_nonneg (nf0 i) (nf0 i))
    have M := mul_nonneg U0 e0
    have N := mul_nonneg (mul_nonneg (mul_nonneg h0 p0) S) nb0
    dsimp [a,SF]
    grind only
  intro j
  have A := hrow j
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left Z' (mul_nonneg h0 nb0)
  have C := AwgnFieldToolkit.mul_le_mul_of_nonneg_right small (mul_nonneg (by grind : (0:R)≤2) a0)
  have ID : (h*NB)*(2*((v:R)*(NB*a)))=(h*((v:R)*(NB*NB)))*(2*a) := by grind only
  rw [ID] at B
  have D := le_trans B C
  change realAbs (xB j)≤a+h*NB*weightedMagnitude n xB at A
  have K : (1/2:R)*(2*a)=a := by grind
  rw [K] at D
  dsimp [a,U] at A D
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
