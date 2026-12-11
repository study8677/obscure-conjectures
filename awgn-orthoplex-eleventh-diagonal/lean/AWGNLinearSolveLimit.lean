import AWGNLinearSolve

namespace AwgnCompletion

open AwgnFieldProjection (matVec matVec_sub finSum basisVec)

local notation "R" => RatCompletion

theorem limit_matVec {n : Nat} (A : Nat→Fin n→Fin n→R) (v : Nat→Fin n→R)
    (A0 : Fin n→Fin n→R) (v0 : Fin n→R)
    (hA : ∀ i j, RealConverges (fun t=>A t i j) (A0 i j))
    (hv : ∀ i, RealConverges (fun t=>v t i) (v0 i)) :
    ∀ i, RealConverges (fun t=>matVec (A t) (v t) i) (matVec A0 v0 i) :=
  fun i => limit_finSum _ _ (fun j => limit_mul _ _ _ _ (hA i j) (hv j))

theorem near_identity_limit_box {n : Nat} (M : Nat→Fin n→Fin n→R)
    (hM : ∀ i j, RealConverges (fun t=>M t i j) (eye n i j)) :
    ∃ δ:R, (n:R)*δ≤1/2 ∧ ∃ N, ∀ t, N≤t → ∀ i j,
      -δ≤M t i j-eye n i j ∧ M t i j-eye n i j≤δ := by
  let δ : R := (1/2)/((n:R)+1)
  have hn : 0≤(n:R) := by
    change ofRat 0 ≤ ofRat (n:Rat)
    apply (rat_le_iff 0 (n:Rat)).mpr
    exact_mod_cast Nat.zero_le n
  have hp : 0<(n:R)+1 := by grind
  have hd : δ*((n:R)+1)=1/2 := AwgnFieldToolkit.div_mul_cancel (by grind)
  have hδ : 0<δ := by
    by_cases H : 0<δ
    · exact H
    have hle : δ≤0 := by grind
    have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hle (AwgnFieldToolkit.le_of_lt hp)
    rw [hd,AwgnFieldToolkit.zero_mul] at J
    grind
  refine ⟨δ, by grind, ?_⟩
  apply cofinite_all_coordinates
  intro i
  apply cofinite_all_coordinates
  intro j
  obtain ⟨N,H⟩ := hM i j δ hδ
  refine ⟨N,fun t ht => ?_⟩
  have Ht := H t ht
  grind

theorem limit_linear_solutions {n : Nat} (A : Nat→Fin n→Fin n→R) (b x : Nat→Fin n→R)
    (A0 : Fin n→Fin n→R) (b0 x0 : Fin n→R)
    (hA : ∀ i j, RealConverges (fun t=>A t i j) (A0 i j))
    (hb : ∀ i, RealConverges (fun t=>b t i) (b0 i))
    (h0 : TrivialKernel A0) (hx0 : matVec A0 x0=b0)
    (hx : ∃ N, ∀ t, N≤t → matVec (A t) (x t)=b t) :
    ∀ i, RealConverges (fun t=>x t i) (x0 i) := by
  let B := matrixInverse A0 h0
  let M : Nat→Fin n→Fin n→R := fun t=>matrixMul B (A t)
  let r : Nat→Fin n→R := fun t i=>b t i-matVec (A t) x0 i
  have hM : ∀ i j, RealConverges (fun t=>M t i j) (eye n i j) := by
    intro i j
    rw [←matrix_inverse_product_left A0 h0]
    exact limit_matrixMul_fixed_left _ _ _ hA i j
  obtain ⟨δ,hδ,N,hN⟩ := near_identity_limit_box M hM
  have hr : ∀ i, RealConverges (fun t=>r t i) 0 := by
    intro i
    have H := limit_sub _ _ _ _ (hb i) (limit_matVec A (fun _=>x0) A0 x0 hA
      (fun j=>limit_const (x0 j)) i)
    rw [hx0,show b0 i-b0 i=0 by grind] at H
    exact H
  have hBr : ∀ i, RealConverges (fun t=>matVec B (r t) i) 0 := by
    intro i
    have H := limit_matVec (fun _=>B) r B (fun _=>0) (fun j k=>limit_const (B j k)) hr i
    have E : matVec B (fun _=>0) i=0 := by
      simp [matVec,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
    rwa [E] at H
  obtain ⟨J,hJ⟩ := hx
  intro i ε hε
  let C : R := ε/4
  have hC : 0<C := by dsimp [C]; grind
  have cutoff : ∃ K, ∀ t, K≤t → ∀ j, -C≤matVec B (r t) j ∧ matVec B (r t) j≤C := by
    apply cofinite_all_coordinates
    intro j
    obtain ⟨K,hK⟩ := hBr j C hC
    exact ⟨K, fun t ht=>by have H := hK t ht; grind⟩
  obtain ⟨K,hK⟩ := cutoff
  refine ⟨max (max N J) K, fun t ht=>?_⟩
  have hNJ := Nat.le_trans (Nat.le_max_left (max N J) K) ht
  have E : matVec (M t) (fun j=>x t j-x0 j) = matVec B (r t) := by
    dsimp [M]
    rw [matrix_mul_matVec,matVec_sub,hJ t (Nat.le_trans (Nat.le_max_right N J) hNJ)]
  have Q := near_identity_solution_bound (M t) δ C hδ
    (hN t (Nat.le_trans (Nat.le_max_left N J) hNJ)) (fun j=>x t j-x0 j)
    (by intro j; rw [E]; exact hK t (Nat.le_trans (Nat.le_max_right (max N J) K) ht) j) i
  dsimp [C] at Q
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
