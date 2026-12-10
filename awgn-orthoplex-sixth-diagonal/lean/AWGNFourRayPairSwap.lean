import AWGNProjectionReindex
import AWGNPhysicalFourRayEdges
import AWGNPhysicalMixedGroupLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum CoordinateIndependent)

def swapFourRayPairs (i : Fin 5) : Fin 5 := if h : i.val<4 then
  ⟨(i.val+2)%4,by omega⟩ else i

theorem swap_four_ray_pairs_involutive (i : Fin 5) :
    swapFourRayPairs (swapFourRayPairs i)=i := by
  have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases E with E|E|E|E|E <;> subst i <;> decide

theorem swap_four_ray_source (i : Fin 2) :
    swapFourRayPairs (triA (b:=2) (f:=1) i)=triB (a:=2) (f:=1) i := by
  have E : i=0 ∨ i=1 := by omega
  rcases E with E|E <;> subst i <;> decide

theorem swap_four_ray_receiver (i : Fin 2) :
    swapFourRayPairs (triB (a:=2) (f:=1) i)=triA (b:=2) (f:=1) i := by
  rw [←swap_four_ray_source,swap_four_ray_pairs_involutive]

theorem swap_four_ray_residual :
    swapFourRayPairs (triF (a:=2) (b:=2) (0:Fin 1))=triF (a:=2) (b:=2) (0:Fin 1) := by decide

theorem physical_pair_axes_swap {d : Nat} (x y : Fin 5→Fin d→R)
    (h : CoordinateIndependent (physicalAxis x y)) :
    CoordinateIndependent (physicalAxis (fun i=>x (swapFourRayPairs i)) (fun i=>y (swapFourRayPairs i))) :=
  coordinate_independent_reindex (physicalAxis x y) swapFourRayPairs swapFourRayPairs
    swap_four_ray_pairs_involutive swap_four_ray_pairs_involutive h

theorem physical_pair_residual_swap {d : Nat} (x y : Fin 5→Fin d→R)
    (h : CoordinateIndependent (physicalAxis x y)) (X : Fin d→R) :
    orthogonalResidual (physicalAxis (fun i=>x (swapFourRayPairs i)) (fun i=>y (swapFourRayPairs i)))
      (physical_pair_axes_swap x y h) X=orthogonalResidual (physicalAxis x y) h X :=
  orthogonal_residual_reindex (physicalAxis x y) swapFourRayPairs swapFourRayPairs
    swap_four_ray_pairs_involutive swap_four_ray_pairs_involutive h (physical_pair_axes_swap x y h) X

theorem physical_pair_scaled_profile_budget_swap {d : Nat} (x y : Fin 5→Fin d→R) (T : R) :
    let N := siteProfile (scaledCenter x y T)
    let Ns := siteProfile (scaledCenter (fun i=>x (swapFourRayPairs i)) (fun i=>y (swapFourRayPairs i)) T)
    finSum (fun i=>Ns i*Ns i)=finSum (fun i=>N i*N i) := by
  intro N Ns
  exact fin_sum_reindex swapFourRayPairs swapFourRayPairs swap_four_ray_pairs_involutive swap_four_ray_pairs_involutive (fun i=>N i*N i)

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
