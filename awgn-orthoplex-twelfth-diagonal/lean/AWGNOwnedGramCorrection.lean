import AWGNOwnedTargetAbsorption

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_scale finSum_nonneg)
open AwgnFieldToolkit (mul_nonneg le_trans)

/-- Full three-group projection budget with different source/target block
and row counts. The owner maps can duplicate the triple's affine rows.
Scales are explicit so no equality of diverging scales is presumed. -/
theorem owned_gram_mixed_correction {a b u v f : Nat}
    (ρ : Fin u→Fin a) (σ : Fin v→Fin b)
    (NA : Fin u→R) (NB : Fin v→R) (NF : Fin f→R)
    (α : Fin a→R) (β : Fin b→R) (D : Fin a→Fin b→R)
    (xA yA : Fin u→R) (xB yB rhs : Fin v→R) (xF yF : Fin f→R)
    (BA : Fin v→Fin u→R) (BB : Fin v→Fin v→R) (BF : Fin v→Fin f→R)
    (s g h p q LA LB : R)
    (s0 : 0≤s) (g0 : 0≤g) (h0 : 0≤h) (p0 : 0≤p) (q0 : 0≤q)
    (la0 : 0≤LA) (lb0 : 0≤LB)
    (nb0 : ∀ j,0≤NB j) (α0 : ∀ i,0≤α i) (β0 : ∀ j,0≤β j)
    (D0 : ∀ i j,0≤D i j)
    (aBal : ∀ i,NA i≤LA*α (ρ i)) (bBal : ∀ j,NB j≤LB*β (σ j))
    (small : h*finSum (fun j=>NB j*NB j)≤1/2)
    (gA : ∀ i,realAbs (xA i)≤p*NA i) (gF : ∀ i,realAbs (xF i)≤p*NF i)
    (uA : ∀ i,realAbs (yA i)≤s*finSum (fun j=>β j*D (ρ i) j))
    (uB : ∀ j,realAbs (yB j)≤q*NB j) (uF : ∀ i,realAbs (yF i)≤q*NF i)
    (RHS : ∀ j,realAbs (rhs j)≤s*finSum (fun i=>α i*D i (σ j)))
    (cA : ∀ j i,realAbs (BA j i)≤g*D (ρ i) (σ j))
    (cB : ∀ j i,realAbs (BB j i)≤h*NB j*NB i)
    (cF : ∀ j i,realAbs (BF j i)≤h*NB j*NF i)
    (eq : ∀ j,xB j=rhs j+finSum (fun i=>BA j i*xA i)+finSum (fun i=>BB j i*xB i)+
      finSum (fun i=>BF j i*xF i)) :
    let E := finSum (fun j=>β j*finSum (fun i=>α i*D i j))
    let SB := finSum (fun j=>NB j*NB j)
    let SF := finSum (fun i=>NF i*NF i)
    realAbs (finSum (fun i=>xA i*yA i)+finSum (fun j=>xB j*yB j)+finSum (fun i=>xF i*yF i))≤
      (s*p)*((u:R)*LA)*E+
      2*q*((s+(g*p)*((u:R)*LA))*((v:R)*LB)*E+(h*p*SF)*SB)+p*q*SF := by
  intro E SB SF
  let da := fun i=>finSum (fun j=>β j*D i j)
  let db := fun j=>finSum (fun i=>α i*D i j)
  have da0 i : 0≤da i := finSum_nonneg _ (fun j=>mul_nonneg (β0 j) (D0 i j))
  have db0 j : 0≤db j := finSum_nonneg _ (fun i=>mul_nonneg (α0 i) (D0 i j))
  have EA : finSum (fun i=>α i*da i)=E := multiscale_weighted_deficit_swap α β D
  have LA' : 0≤(u:R)*LA := mul_nonneg (show (0:R)≤(u:R) by grind) la0
  let U := s+(g*p)*((u:R)*LA)
  have U0 : 0≤U := by
    dsimp [U]
    have H := mul_nonneg (mul_nonneg g0 p0) LA'
    grind only
  have RA j := owned_source_gram_sum ρ NA xA (BA j) α (fun i=>D i (σ j)) p g LA
    p0 g0 la0 α0 (fun i=>D0 i (σ j)) aBal gA (cA j)
  have RB j : realAbs (finSum (fun i=>BB j i*xB i))≤
      h*NB j*weightedMagnitude NB xB := by
    have H := multiscale_target_dot_budget NB xB (BB j) _ (h*NB j) (mul_nonneg h0 (nb0 j)) (cB j)
      AwgnFieldToolkit.le_refl
    have F : (fun i=>BB j i*xB i)=(fun i=>xB i*BB j i) := by funext i;grind only
    rwa [F]
  have RF j : realAbs (finSum (fun i=>BF j i*xF i))≤(h*p*SF)*NB j := by
    have Q := abs_sum_of_caps (fun i=>BF j i*xF i) (fun i=>(h*p*NB j)*(NF i*NF i))
      (fun i=>by
        have T := abs_product_of_caps (BF j i) (xF i) (h*NB j*NF i) (p*NF i) (cF j i) (gF i)
        have FE : (h*NB j*NF i)*(p*NF i)=(h*p*NB j)*(NF i*NF i) := by grind only
        rwa [FE] at T)
    rw [finSum_scale] at Q
    dsimp [SF]
    grind only
  have hrow j : realAbs (xB j)≤U*db (σ j)+(h*p*SF)*NB j+h*NB j*weightedMagnitude NB xB := by
    apply multiscale_abs_of_box
    rw [eq j]
    have P := realAbs_bounds (rhs j)
    have A := realAbs_bounds (finSum (fun i=>BA j i*xA i))
    have B := realAbs_bounds (finSum (fun i=>BB j i*xB i))
    have F := realAbs_bounds (finSum (fun i=>BF j i*xF i))
    have Q := RHS j
    change realAbs (rhs j)≤s*db (σ j) at Q
    have Rj := RA j
    change realAbs (finSum (fun i=>BA j i*xA i))≤(g*p)*((u:R)*LA)*db (σ j) at Rj
    have Rb := RB j
    have Rf := RF j
    dsimp [U]
    constructor <;> grind only
  have Z := multiscale_owned_target_group_budget σ NB xB β db U (h*p*SF) h LB nb0 β0 db0 U0 lb0
    bBal small hrow
  have AA := owned_source_gram_sum ρ NA xA yA α da p s LA p0 s0 la0 α0 da0 aBal gA uA
  rw [EA] at AA
  have A : realAbs (finSum (fun i=>xA i*yA i))≤(s*p)*((u:R)*LA)*E := by
    have F : (fun i=>xA i*yA i)=(fun i=>yA i*xA i) := by funext i;grind only
    rwa [F]
  have B := multiscale_target_dot_budget NB xB yB _ q q0 uB Z
  have F := abs_sum_of_caps (fun i=>xF i*yF i) (fun i=>(p*q)*(NF i*NF i))
    (fun i=>by
      have H := abs_product_of_caps (xF i) (yF i) (p*NF i) (q*NF i) (gF i) (uF i)
      have E : (p*NF i)*(q*NF i)=(p*q)*(NF i*NF i) := by grind only
      rwa [E] at H)
  rw [finSum_scale] at F
  change realAbs (finSum (fun i=>xF i*yF i))≤p*q*SF at F
  change realAbs (finSum (fun i=>xB i*yB i))≤
    q*(2*(U*((v:R)*LB)*E+(h*p*SF)*SB)) at B
  apply multiscale_abs_of_box
  have xa := realAbs_bounds (finSum (fun i=>xA i*yA i))
  have xb := realAbs_bounds (finSum (fun i=>xB i*yB i))
  have xf := realAbs_bounds (finSum (fun i=>xF i*yF i))
  dsimp [U] at B
  constructor <;> grind only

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
