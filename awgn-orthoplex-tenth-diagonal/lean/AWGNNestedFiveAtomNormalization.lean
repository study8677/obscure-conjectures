import AWGNEighthExteriorFiveSites
import AWGNDualThreeBlockScaleLimits
import AWGNDualOwnRowsAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos div_mul_cancel)

set_option maxHeartbeats 1500000 in
theorem nested_five_atom_normalize {n d : Nat}
    (W : Fin n→Fin d→R) (hw : CoordinateIndependent W) (Z : Fin 5→Fin d→R) (w : Fin 5→R)
    (wp : ∀ i,0<w i)
    (zero : ∀ j,coordinates (fun i=>orthogonalResidual W hw (Z i)) w j=0) :
    let m := finSum w
    let θ := fun i=>w i/m
    0<m ∧ (∀ i,0<θ i) ∧ finSum θ=1 ∧
      (∀ j,orthogonalResidual W hw (coordinates Z θ) j=0) := by
  intro m θ
  have w0 i : 0≤w i := le_of_lt (wp i)
  have mp : 0<m := by
    have H := nonnegative_finSum_term_le w w0 (0:Fin 5)
    have B := wp 0
    dsimp only [m]
    grind only
  have pos i : 0<θ i := (dual_positive_quantities_nonzero _ _ (wp i) mp).2.2.2
  have θE : θ=(fun i=>(1/m)*w i) := by funext i;dsimp only [θ];grind only
  have I := div_mul_cancel (a:=1) (show m≠0 by grind only)
  have sum : finSum θ=1 := by rw [θE,AwgnFieldProjection.finSum_scale];exact I
  refine ⟨mp,pos,sum,fun j=>?_⟩
  rw [weighted_projection_residual_commute,θE,AwgnFieldProjection.coordinates_scale]
  change (1/m)*coordinates (fun i=>orthogonalResidual W hw (Z i)) w j=0
  rw [zero j,AwgnFieldToolkit.mul_zero]

set_option maxHeartbeats 2700000 in
theorem nested_five_atom_weight_total_comparable
    (Θ B : Fin 2→R) (μ r : R) (Θ' B' : Fin 2→R) (μ' : R)
    (am : finSum Θ+μ=1) (bm : finSum B=1)
    (Ar : ∀ i,Θ i≤2*Θ' i ∧ Θ' i≤2*Θ i)
    (Br : ∀ i,r*B i≤2*B' i ∧ B' i≤2*(r*B i))
    (Dr : μ≤2*μ' ∧ μ'≤2*μ) :
    let m := finSum (exteriorSites Θ' B' μ')
    1+r≤2*m ∧ m≤2*(1+r) := by
  intro m
  have A0 := AwgnFieldProjection.finSum_le _ _ (fun i=>(Ar i).1)
  have A1 := AwgnFieldProjection.finSum_le _ _ (fun i=>(Ar i).2)
  have B0 := AwgnFieldProjection.finSum_le _ _ (fun i=>(Br i).1)
  have B1 := AwgnFieldProjection.finSum_le _ _ (fun i=>(Br i).2)
  rw [AwgnFieldProjection.finSum_scale] at A0 A1
  rw [AwgnFieldProjection.finSum_scale,AwgnFieldProjection.finSum_scale,bm] at B0
  have C : (fun i=>2*(r*B i))=(fun i=>(2*r)*B i) := by funext i;grind only
  rw [C,AwgnFieldProjection.finSum_scale,bm] at B1
  dsimp only [m]
  rw [exterior_sites_finSum]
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
