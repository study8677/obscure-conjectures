import AWGNFifthUnboundedReduction

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale
  finSum_sub finSum_nonneg)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-- Each nonnegative site deficit is controlled by the weighted block
deficit if each convex weight has a uniform positive floor. -/
theorem weighted_deficit_dominates_entries {a b : Nat}
    (p : Fin a→R) (q : Fin b→R) (D : Fin a→Fin b→R) (τ : R)
    (hD : ∀ i j,0≤D i j) (hτ : 0<τ) (hWeights : ∀ i j,τ≤p i*q j) :
    let E := finSum (fun i=>finSum (fun j=>p i*q j*D i j))
    (0≤E) ∧ ∀ i j,D i j≤E/τ := by
  intro E
  have nonneg i j := mul_nonneg (show 0≤p i*q j by have h:=hWeights i j;grind) (hD i j)
  have nrow i := finSum_nonneg (fun j=>p i*q j*D i j) (nonneg i)
  refine ⟨finSum_nonneg _ nrow,fun i j=>?_⟩
  have H := mul_le_mul_of_nonneg_right (hWeights i j) (hD i j)
  have Hrow := finite_sum_entry_le (fun l=>p i*q l*D i l) (nonneg i) j
  have S := finite_sum_entry_le (fun l=>finSum (fun k=>p l*q k*D l k)) nrow i
  have G : τ*D i j≤E := AwgnFieldToolkit.le_trans H (AwgnFieldToolkit.le_trans Hrow S)
  have Q : E/τ*τ=E := AwgnFieldToolkit.div_mul_cancel (by grind)
  apply PlanarAux.planar_le_of_pos_mul_right hτ
  rw [Q]
  grind

/-- Positive barycentric weights give a uniform, pair-deficit-dependent
bound for difference frames in two cross-interacting blocks. The four
differences are the unnormalized frame entries; the result makes no
assumption on the number of points or equality of the weights. -/
theorem convex_block_difference_slack {a b d : Nat}
    (X : Fin a→Fin d→R) (Y : Fin b→Fin d→R)
    (p : Fin a→R) (q : Fin b→R) (s K τ : R)
    (pm : finSum p=1) (qm : finSum q=1)
    (hτ : 0<τ) (hWeights : ∀ i j,τ≤p i*q j)
    (cap : ∀ i j,s*dot (X i) (Y j)≤K) :
    let E := K-s*dot (coordinates X p) (coordinates Y q)
    (0≤E) ∧
    (∀ i i' j,realAbs (s*dot (fun k=>X i k-X i' k) (Y j))≤E/τ) ∧
    (∀ i i' j j',realAbs (s*dot (fun k=>X i k-X i' k) (fun k=>Y j k-Y j' k))≤2*(E/τ)) := by
  intro E
  let A := fun i j=>s*dot (X i) (Y j)
  let D := fun i j=>K-A i j
  have H := weighted_deficit_dominates_entries p q D τ
    (fun i j=>by have S:=cap i j;dsimp [D,A];grind) hτ hWeights
  have Eq : finSum (fun i=>finSum (fun j=>p i*q j*D i j))=E := by
    have E₁ (i : Fin a) : (fun j=>p i*q j*D i j)=
        (fun j=>(K*p i)*q j-p i*q j*A i j) := by
      funext j
      dsimp [D]
      grind
    have E₂ : (fun i=>finSum (fun j=>p i*q j*D i j))=
        (fun i=>K*p i-finSum (fun j=>p i*q j*A i j)) := by
      funext i
      rw [E₁ i,finSum_sub,finSum_scale,qm]
      grind
    rw [E₂,finSum_sub,finSum_scale,pm]
    change K*1-finSum (fun i=>finSum (fun j=>p i*q j*(s*dot (X i) (Y j))))=E
    rw [weighted_cross_centroid_score]
    dsimp [E]
    grind
  change 0≤finSum (fun i=>finSum (fun j=>p i*q j*D i j)) ∧
    ∀ i j,D i j≤(finSum (fun i=>finSum (fun j=>p i*q j*D i j)))/τ at H
  rw [Eq] at H
  have dlo i j : 0≤D i j := by have S:=cap i j;dsimp [D,A];grind
  refine ⟨H.1,?_,?_⟩
  · intro i i' j
    have Eq₁ : s*dot (fun k=>X i k-X i' k) (Y j)=D i' j-D i j := by
      rw [dot_comm,AwgnFieldProjection.dot_sub,dot_comm (Y j) (X i),dot_comm (Y j) (X i')]
      dsimp [D,A]
      grind
    rw [Eq₁]
    apply multiscale_abs_of_box
    have A := H.2 i j
    have B := H.2 i' j
    have C := dlo i j
    have D' := dlo i' j
    constructor <;> grind
  · intro i i' j j'
    have Eq₁ : s*dot (fun k=>X i k-X i' k) (fun k=>Y j k-Y j' k)=
        D i' j+D i j'-D i j-D i' j' := by
      rw [AwgnFieldProjection.dot_sub]
      rw [dot_comm (fun k=>X i k-X i' k) (Y j),dot_comm (fun k=>X i k-X i' k) (Y j'),
        AwgnFieldProjection.dot_sub,AwgnFieldProjection.dot_sub]
      rw [dot_comm (Y j) (X i),dot_comm (Y j) (X i'),dot_comm (Y j') (X i),dot_comm (Y j') (X i')]
      dsimp [D,A]
      grind
    rw [Eq₁]
    apply multiscale_abs_of_box
    have A := H.2 i j
    have B := H.2 i' j
    have C := H.2 i j'
    have D' := H.2 i' j'
    have A' := dlo i j
    have B' := dlo i' j
    have C' := dlo i j'
    have F' := dlo i' j'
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
