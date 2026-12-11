import AWGNFifthDiagonalReduction

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_le
  finSum_add finSum_scale)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-- The distinct site cross score represents the weighted centroid score
exactly. No independence or geometry assumption is used. -/
theorem weighted_cross_centroid_score {a b d : Nat}
    (X : Fin a→Fin d→R) (Y : Fin b→Fin d→R) (p : Fin a→R) (q : Fin b→R)
    (s : R) :
    finSum (fun i=>finSum (fun j=>p i*q j*(s*dot (X i) (Y j)))) =
      s*dot (coordinates X p) (coordinates Y q) := by
  have E (i : Fin a) : (fun j=>p i*q j*(s*dot (X i) (Y j)))=
      fun j=>(p i*s)*(q j*dot (X i) (Y j)) := by
    funext j
    grind
  have H : (fun i=>finSum (fun j=>p i*q j*(s*dot (X i) (Y j))))=
      fun i=>s*(p i*dot (X i) (coordinates Y q)) := by
    funext i
    rw [E i,finSum_scale,←dot_coordinates]
    grind
  rw [H,finSum_scale,dot_comm (coordinates X p),dot_coordinates]
  have Q : (fun i=>p i*dot (X i) (coordinates Y q))=
      fun i=>p i*dot (coordinates Y q) (X i) := by
    funext i
    rw [dot_comm (X i)]
  rw [Q]

/-- A normalized convex block has at least the same tangent mass as a
paired block if all site weight products are at most one quarter. The
more general constant c allows vanishing excess above one quarter. -/
theorem weighted_singular_cross_tangent {a b d : Nat}
    (X : Fin a→Fin d→R) (Y : Fin b→Fin d→R) (p : Fin a→R) (q : Fin b→R)
    (hp : ∀ i,0≤p i) (hq : ∀ j,0≤q j) (pm : finSum p=1) (qm : finSum q=1)
    (s c : R) (hc : ∀ i j,p i*q j≤c)
    (φ : R→R) (hφ0 : ∀ z,0≤φ z) (hφ1 : ∀ z,1+z≤φ z) :
    1+s*dot (coordinates X p) (coordinates Y q)≤
      c*finSum (fun i=>finSum (fun j=>φ (s*dot (X i) (Y j)))) := by
  let w := fun i j=>p i*q j
  let v := fun i j=>s*dot (X i) (Y j)
  have near i j : w i j*(1+v i j)≤c*φ (v i j) := by
    have A := mul_le_mul_of_nonneg_left (hφ1 (v i j)) (mul_nonneg (hp i) (hq j))
    have B := mul_le_mul_of_nonneg_right (hc i j) (hφ0 (v i j))
    exact AwgnFieldToolkit.le_trans A B
  have L := finSum_le (fun i=>finSum (fun j=>w i j*(1+v i j)))
    (fun i=>finSum (fun j=>c*φ (v i j)))
    (fun i=>finSum_le _ _ (near i))
  have A (i : Fin a) : (fun j=>w i j*(1+v i j))=
      fun j=>w i j+w i j*v i j := by
    funext j
    grind
  have B : (fun i=>finSum (fun j=>w i j*(1+v i j)))=
      (fun i=>p i+finSum (fun j=>w i j*v i j)) := by
    funext i
    rw [A i,finSum_add]
    change finSum (fun j=>p i*q j)+_ = _
    rw [finSum_scale,qm]
    grind
  have C : (fun i=>finSum (fun j=>c*φ (v i j)))=
      fun i=>c*finSum (fun j=>φ (v i j)) := funext (fun i=>finSum_scale _ _)
  rw [B,finSum_add,pm,C,finSum_scale] at L
  change 1+finSum (fun i=>finSum (fun j=>p i*q j*(s*dot (X i) (Y j))))≤_ at L
  rw [weighted_cross_centroid_score] at L
  exact L

theorem half_weight_product_cap (p q : R) (hq : 0≤q)
    (hp' : 2*p≤1) (hq' : 2*q≤1) : p*q≤(1:R)/4 := by
  have A := mul_le_mul_of_nonneg_right (show p≤1/2 by grind) hq
  have B := mul_le_mul_of_nonneg_left (show q≤1/2 by grind) (show 0≤(1:R)/2 by grind)
  grind

theorem half_weighted_singular_cross_tangent {a b d : Nat}
    (X : Fin a→Fin d→R) (Y : Fin b→Fin d→R) (p : Fin a→R) (q : Fin b→R)
    (hp : ∀ i,0≤p i ∧ 2*p i≤1) (hq : ∀ j,0≤q j ∧ 2*q j≤1)
    (pm : finSum p=1) (qm : finSum q=1) (s : R)
    (φ : R→R) (hφ0 : ∀ z,0≤φ z) (hφ1 : ∀ z,1+z≤φ z) :
    4+4*s*dot (coordinates X p) (coordinates Y q)≤
      finSum (fun i=>finSum (fun j=>φ (s*dot (X i) (Y j)))) := by
  have H := weighted_singular_cross_tangent X Y p q (fun i=>(hp i).1) (fun j=>(hq j).1)
    pm qm s (1/4) (fun i j=>half_weight_product_cap _ _ (hq j).1 (hp i).2 (hq j).2)
    φ hφ0 hφ1
  have L := mul_le_mul_of_nonneg_right H (show 0≤(4:R) by grind)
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
