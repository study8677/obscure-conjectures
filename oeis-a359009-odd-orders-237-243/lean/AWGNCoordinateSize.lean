import AWGNNormalAmplitude
import AWGNProjectionBound

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_le finSum_nonneg finSum_single finSum_add
  finSum_scale coordinates matVec dot)
local notation "R" => RatCompletion

noncomputable def coordSize {d : Nat} (x : Fin d→R) : R := finSum (fun j=>realAbs (x j))

theorem abs_le_box (x C : R) (h : -C≤x ∧ x≤C) : realAbs x≤C := by
  unfold realAbs
  split <;> grind

theorem coord_size_nonnegative {d : Nat} (v : Fin d→R) : 0≤coordSize v :=
  finSum_nonneg _ (fun j=>(realAbs_bounds (v j)).1)

theorem coord_size_contains {d : Nat} (v : Fin d→R) (i : Fin d) :
    -coordSize v≤v i ∧ v i≤coordSize v := by
  have H : realAbs (v i)≤coordSize v := by
    unfold coordSize
    rw [←finSum_single (fun j=>realAbs (v j)) i]
    apply finSum_le
    intro j
    split
    · exact AwgnFieldToolkit.le_refl
    · exact (realAbs_bounds (v j)).1
  have Q := realAbs_bounds (v i)
  grind

theorem coord_size_of_box {d : Nat} (v : Fin d→R) (C : R) (h : ∀ j,-C≤v j ∧ v j≤C) :
    coordSize v≤(d:R)*C := by
  unfold coordSize
  rw [←finSum_const_real]
  exact finSum_le _ _ (fun i=>abs_le_box _ C (h i))

theorem coord_size_limit_zero {d : Nat} (v : Nat→Fin d→R)
    (h : ∀ i,RealConverges (fun t=>v t i) 0) :
    RealConverges (fun t=>coordSize (v t)) 0 := by
  have H := limit_finSum (fun t i=>realAbs (v t i)) (fun (_ : Fin d)=> (0:R))
    (fun i=>realAbs_limit_zero _ (h i))
  rw [AwgnFieldProjection.finSum_zero] at H
  exact H

theorem coord_size_decomposed_le {d : Nat} (x z p : Fin d→R) (δ : R)
    (h : ∀ j,x j=δ*z j+p j) : coordSize x≤realAbs δ*coordSize z+coordSize p := by
  unfold coordSize
  rw [←finSum_scale,←finSum_add]
  apply finSum_le
  intro j
  rw [h j]
  have H := real_mul_cap δ (z j) (realAbs δ) (realAbs (z j))
    ⟨(realAbs_bounds δ).2.1,(realAbs_bounds δ).2.2⟩
    ⟨(realAbs_bounds (z j)).2.1,(realAbs_bounds (z j)).2.2⟩
  have J := realAbs_bounds (p j)
  exact abs_le_box _ _ ⟨by grind,by grind⟩

theorem moving_projection_size_absorbed {n d : Nat}
    (D : Fin n→Fin d→R) (A : Fin n→Fin n→R) (x z : Fin d→R) (δ B L U M : R)
    (hA : ∀ i j,-B≤A i j ∧ A i j≤B)
    (hD : ∀ i j,-L≤D i j ∧ D i j≤L)
    (hB : 0≤B) (hL : 0≤L) (hM : 0≤M)
    (hp : ∀ i,-(U+M*coordSize x)≤dot (D i) x ∧ dot (D i) x≤U+M*coordSize x)
    (h : ∀ j,x j=δ*z j+coordinates D (matVec A (fun i=>dot (D i) x)) j)
    (hSmall : ((d:R)*((n:R)*(n:R))*B*L)*M≤1/2) :
    let F := (d:R)*((n:R)*(n:R))*B*L
    let p := coordinates D (matVec A (fun i=>dot (D i) x))
    coordSize p ≤ 2*F*U+2*(F*M)*(realAbs δ*coordSize z) := by
  intro F p
  have hn : 0≤(n:R) := by
    change ofRat 0 ≤ ofRat (n:Rat)
    apply (rat_le_iff 0 (n:Rat)).mpr
    exact_mod_cast Nat.zero_le n
  have hd : 0≤(d:R) := by
    change ofRat 0 ≤ ofRat (d:Rat)
    apply (rat_le_iff 0 (d:Rat)).mpr
    exact_mod_cast Nat.zero_le d
  have hF : 0≤F := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hd
      (AwgnFieldToolkit.mul_nonneg hn hn)) hB) hL
  have e := projection_coordinates_box D A x B (U+M*coordSize x) L hA hD hp
  have ep := coord_size_of_box p _ e
  have T : coordSize p≤F*U+(F*M)*coordSize x := by dsimp only [F];grind
  have comb := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (coord_size_decomposed_le x z p δ h)
    (AwgnFieldToolkit.mul_nonneg hF hM)
  have T' : coordSize p≤F*U+(F*M)*(realAbs δ*coordSize z+coordSize p) := by grind
  have Q := absorb_moving_projection_coordinate_error (coordSize p)
    (realAbs δ*coordSize z) (F*U) (F*M) (coord_size_nonnegative p)
    (AwgnFieldToolkit.mul_nonneg hF hM) hSmall T'
  grind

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
