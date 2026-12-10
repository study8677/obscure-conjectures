import AWGNCentroidBlockSlack
import AWGNGlobalTangentLower

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_sub dot coordinates dot_sub dot_comm)

theorem site_deficit_below_centroid_deficit {m n d : Nat}
    (X : Fin m→Fin d→R) (Y : Fin n→Fin d→R) (p : Fin m→R) (q : Fin n→R) (U : R)
    (hp : finSum p=1) (hq : finSum q=1)
    (hpo : ∀ i,0≤p i) (hqo : ∀ j,0≤q j) (h : ∀ i j,dot (X i) (Y j)≤U)
    (i : Fin m) (j : Fin n) :
    p i*q j*(U-dot (X i) (Y j)) ≤ U-dot (coordinates X p) (coordinates Y q) := by
  let A : Fin m→Fin n→R := fun i j=>p i*q j*(U-dot (X i) (Y j))
  have N : ∀ i j,0≤A i j := fun i j=>AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (hpo i) (hqo j)) (show 0≤U-dot (X i) (Y j) by have H:=h i j;grind)
  have H₁ := finite_sum_entry_le (A i) (N i) j
  have H₂ := finite_sum_entry_le (fun i=>finSum (A i))
    (fun i=>AwgnFieldProjection.finSum_nonneg _ (N i)) i
  have T : finSum (fun i=>finSum (A i))=U-dot (coordinates X p) (coordinates Y q) := by
    have E : (fun i=>finSum (A i)) =
        (fun i=>finSum (fun j=>U*(p i*q j)) -
                  finSum (fun j=>p i*q j*(1*dot (X i) (Y j)))) := by
      funext i
      rw [←finSum_sub]
      congr
      funext j
      dsimp [A]
      grind
    have Q : (fun i=>finSum (fun j=>U*(p i*q j))) =
        (fun i=>U*finSum (fun j=>p i*q j)) := by
      funext i
      rw [AwgnFieldProjection.finSum_scale]
    rw [E,finSum_sub,weighted_cross_dot_equals_centroid,Q,
      AwgnFieldProjection.finSum_scale,product_sum,hp,hq]
    grind
  change A i j≤_
  rw [←T]
  exact AwgnFieldToolkit.le_trans H₁ H₂

/-- Off-diagonal internal Gram entries are controlled by the same block-pair slack. -/
theorem cross_difference_only_pair_slack {m n d : Nat}
    (X : Fin m→Fin d→R) (Y : Fin n→Fin d→R) (p : Fin m→R) (q : Fin n→R) (U c : R)
    (hp : finSum p=1) (hq : finSum q=1) (hc : 0<c)
    (hpo : ∀ i,c≤p i) (hqo : ∀ j,c≤q j) (h : ∀ i j,dot (X i) (Y j)≤U)
    (i i' : Fin m) (j j' : Fin n) :
    let S := U-dot (coordinates X p) (coordinates Y q)
    let v := dot (fun a=>X i a-X i' a) (fun a=>Y j a-Y j' a)
    (0-2*S≤(c*c)*v ∧ (c*c)*v≤2*S) := by
  intro S v
  have P a : 0≤p a := by have H := hpo a; grind
  have Q a : 0≤q a := by have H := hqo a; grind
  have D a b : 0≤(c*c)*(U-dot (X a) (Y b)) ∧ (c*c)*(U-dot (X a) (Y b))≤S := by
    have N : 0≤U-dot (X a) (Y b) := by have T := h a b;grind
    have B := site_deficit_below_centroid_deficit X Y p q U hp hq P Q h a b
    have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (hpo a) (AwgnFieldToolkit.le_of_lt hc)
    have K := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (hqo b) (P a)
    have M : c*c≤p a*q b := AwgnFieldToolkit.le_trans J K
    exact ⟨AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.le_of_lt (AwgnFieldToolkit.mul_pos hc hc)) N,
      AwgnFieldToolkit.le_trans (AwgnFieldToolkit.mul_le_mul_of_nonneg_right M N) B⟩
  have A := D i j
  have B := D i j'
  have C := D i' j
  have E := D i' j'
  have vE : v=dot (X i) (Y j)-dot (X i') (Y j)-dot (X i) (Y j')+dot (X i') (Y j') := by
    dsimp [v]
    rw [dot_sub,dot_comm (fun a=>X i a-X i' a) (Y j),dot_sub,
      dot_comm (fun a=>X i a-X i' a) (Y j'),dot_sub,
      dot_comm (Y j) (X i),dot_comm (Y j) (X i'),
      dot_comm (Y j') (X i),dot_comm (Y j') (X i')]
    grind
  rw [vE]
  constructor <;> grind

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
