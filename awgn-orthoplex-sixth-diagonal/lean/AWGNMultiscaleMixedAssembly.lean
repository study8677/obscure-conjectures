import AWGNMultiscaleMixedEstimate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_scale finSum_swap finSum_nonneg)

theorem multiscale_weighted_deficit_swap {a b : Nat}
    (α : Fin a→R) (β : Fin b→R) (D : Fin a→Fin b→R) :
    finSum (fun i=>α i*finSum (fun j=>β j*D i j)) =
      finSum (fun j=>β j*finSum (fun i=>α i*D i j)) := by
  have H : (fun i=>α i*finSum (fun j=>β j*D i j))=
      (fun i=>finSum (fun j=>α i*(β j*D i j))) := by
    funext i
    rw [finSum_scale]
  have J : (fun j=>β j*finSum (fun i=>α i*D i j))=
      (fun j=>finSum (fun i=>α i*(β j*D i j))) := by
    funext j
    rw [←finSum_scale]
    congr
    funext i
    grind
  rw [H,J,finSum_swap]

/-- Explicit budget for the error between two separately balanced groups.
The middle block is controlled by absorption, not by a common norm for
all large centroids. Constants are displayed so an asymptotic caller can
verify that the coefficient of the weighted deficit goes to zero. -/
theorem multiscale_mixed_dot_budget {a b f : Nat}
    (NA : Fin a→R) (NB : Fin b→R) (NF : Fin f→R)
    (α : Fin a→R) (β : Fin b→R) (D : Fin a→Fin b→R)
    (gA uA : Fin a→R) (gB uB : Fin b→R) (gF uF : Fin f→R)
    (s P Q C LA LB : R)
    (hs : 0≤s) (hP : 0≤P) (hQ : 0≤Q) (hC : 0≤C) (hLA : 0≤LA)
    (hα : ∀ i,0≤α i) (hβ : ∀ j,0≤β j) (hD : ∀ i j,0≤D i j)
    (hNB : ∀ j,0≤NB j)
    (hbalA : ∀ i,NA i≤LA*α i) (hbalB : ∀ j,NB j≤LB*β j)
    (hsmall : (C*s*s)*finSum (fun j=>NB j*NB j)≤1/2)
    (hgA : ∀ i,realAbs (gA i)≤P*s*NA i)
    (huA : ∀ i,realAbs (uA i)≤s*finSum (fun j=>β j*D i j))
    (huB : ∀ i,realAbs (uB i)≤Q*s*NB i)
    (hgF : ∀ i,realAbs (gF i)≤P*s*NF i)
    (huF : ∀ i,realAbs (uF i)≤Q*s*NF i)
    (hrow : ∀ j,realAbs (gB j)≤
       (s+P*s*s*s*LA)*finSum (fun i=>α i*D i j)+
       (C*P*s*s*s*finSum (fun i=>NF i*NF i))*NB j+
       (C*s*s)*NB j*weightedMagnitude NB gB) :
    let E := finSum (fun j=>β j*finSum (fun i=>α i*D i j))
    let SB := finSum (fun j=>NB j*NB j)
    let SF := finSum (fun i=>NF i*NF i)
    realAbs (finSum (fun i=>gA i*uA i)+finSum (fun j=>gB j*uB j)+finSum (fun i=>gF i*uF i))≤
      P*s*s*LA*E+2*(Q*s)*((s+P*s*s*s*LA)*LB*E+(C*P*s*s*s*SF)*SB)+P*Q*s*s*SF := by
  intro E SB SF
  let da := fun i=>finSum (fun j=>β j*D i j)
  let db := fun j=>finSum (fun i=>α i*D i j)
  have hda i : 0≤da i := finSum_nonneg _ (fun j=>AwgnFieldToolkit.mul_nonneg (hβ j) (hD i j))
  have hdb j : 0≤db j := finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα i) (hD i j))
  have A := profile_source_dot_bound NA α da gA uA P s LA hda hP hs hbalA hgA huA
  have EA : finSum (fun i=>α i*da i)=E := multiscale_weighted_deficit_swap α β D
  rw [EA] at A
  have pnon := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hP hs) hs) hs) hLA
  have an : 0≤s+P*s*s*s*LA := by grind
  have cn := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hC hs) hs
  have ⟨M,_⟩ := multiscale_target_group_budget NB β db gB (s+P*s*s*s*LA)
    (C*P*s*s*s*SF) (C*s*s) LB hNB hdb an cn hbalB hsmall hrow
  have B := multiscale_target_dot_budget NB gB uB _ (Q*s)
    (AwgnFieldToolkit.mul_nonneg hQ hs) huB M
  have FF := profile_finite_dot_bound NF gF uF P Q s hgF huF
  change realAbs (finSum (fun i=>gF i*uF i))≤P*Q*s*s*SF at FF
  change realAbs (finSum (fun j=>gB j*uB j))≤(Q*s)*(2*((s+P*s*s*s*LA)*LB*E+
    (C*P*s*s*s*SF)*SB)) at B
  have XA := realAbs_bounds (finSum (fun i=>gA i*uA i))
  have XB := realAbs_bounds (finSum (fun i=>gB i*uB i))
  have XF := realAbs_bounds (finSum (fun i=>gF i*uF i))
  exact multiscale_abs_of_box _ _ ⟨by grind,by grind⟩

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
