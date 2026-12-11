import AWGNDirectionalHalfPlaneFour
import AWGNCompactMixedScaleProfiles
import AWGNSpanningBarycentricAlgebra

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

noncomputable def halfPlaneColor (p : Point) : Fin 3 := by
  classical
  exact if p.y<0 then 0 else if p.y=0 then 1 else 2

theorem halfplane_same_color_positive (a b : Point) (ha : a.x≤0) (hb : b.x≤0)
    (hia : 0<score a a) (hib : 0<score b b) (he : halfPlaneColor a=halfPlaneColor b) :
    0<score a b := by
  have hX := AwgnFieldToolkit.mul_nonneg (show 0≤ -a.x by grind) (show 0≤ -b.x by grind)
  have nt01 : (0:Fin 3)≠1 := by decide
  have nt02 : (0:Fin 3)≠2 := by decide
  have nt12 : (1:Fin 3)≠2 := by decide
  by_cases a0 : a.y<0 <;> by_cases b0 : b.y<0 <;>
      by_cases ae : a.y=0 <;> by_cases be : b.y=0 <;>
      simp [halfPlaneColor,a0,b0,ae,be] at he <;> unfold score at * <;> try (exfalso; grind)
  all_goals
    first
    | have H := AwgnFieldToolkit.mul_pos (show 0< -a.y by grind) (show 0< -b.y by grind)
      grind
    | have H := AwgnFieldToolkit.mul_pos (show 0<a.y by grind) (show 0<b.y by grind)
      grind
    | have H := AwgnFieldToolkit.mul_pos (show 0< -a.x by grind) (show 0< -b.x by grind)
      grind

theorem no_fin_four_injective_three (f : Fin 4→Fin 3)
    (h : ∀ i j,i≠j→f i≠f j) : False := by
  have h01 : (f 0).val≠(f 1).val := fun e=>h 0 1 (by decide) (Fin.ext e)
  have h02 : (f 0).val≠(f 2).val := fun e=>h 0 2 (by decide) (Fin.ext e)
  have h03 : (f 0).val≠(f 3).val := fun e=>h 0 3 (by decide) (Fin.ext e)
  have h12 : (f 1).val≠(f 2).val := fun e=>h 1 2 (by decide) (Fin.ext e)
  have h13 : (f 1).val≠(f 3).val := fun e=>h 1 3 (by decide) (Fin.ext e)
  have h23 : (f 2).val≠(f 3).val := fun e=>h 2 3 (by decide) (Fin.ext e)
  have J0 := (f 0).isLt
  have J1 := (f 1).isLt
  have J2 := (f 2).isLt
  have J3 := (f 3).isLt
  omega

/-- No five nonzero planar vectors are pairwise nonacute. No unit
normalization (and thus no square roots) is needed. -/
theorem no_five_unnormalized_nonacute (z : Fin 5→Point)
    (hpos : ∀ i,0<score (z i) (z i))
    (hneg : ∀ i j,i≠j→score (z i) (z j)≤0) : False := by
  let a := z 0
  let q := fun i : Fin 4=>directedPlane a (z i.succ)
  have hq i : (q i).x≤0 := hneg 0 i.succ (Fin.succ_ne_zero i).symm
  have hqp i : 0<score (q i) (q i) := by
    dsimp only [q]
    rw [directed_plane_score]
    exact AwgnFieldToolkit.mul_pos (hpos 0) (hpos _)
  apply no_fin_four_injective_three (fun i=>halfPlaneColor (q i))
  intro i j ne same
  have G := halfplane_same_color_positive (q i) (q j) (hq i) (hq j) (hqp i) (hqp j) same
  dsimp only [q] at G
  rw [directed_plane_score] at G
  have H := hneg i.succ j.succ (fun eq=>ne (Fin.succ_inj.mp eq))
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (AwgnFieldToolkit.le_of_lt (hpos 0))
  change 0<score (z 0) (z 0)*score (z i.succ) (z j.succ) at G
  grind

end AwgnCompletion.PlanarAux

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
