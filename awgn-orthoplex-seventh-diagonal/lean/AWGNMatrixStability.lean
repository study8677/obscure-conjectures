import AWGNNearIdentity
import OrderedFieldCodeGram

namespace AwgnCompletion

open AwgnFieldProjection (finSum finSum_scale finSum_swap matVec
  finSum_single finSum_zero basisVec coordinates CoordinateIndependent basis_spans)

local notation "R" => RatCompletion

noncomputable def matrixMul {n : Nat} (A B : Fin n→Fin n→R) : Fin n→Fin n→R :=
  fun i j=>finSum (fun k=>A i k*B k j)

theorem matrix_mul_matVec {n : Nat} (A B : Fin n→Fin n→R) (v : Fin n→R) :
    matVec (matrixMul A B) v=matVec A (matVec B v) := by
  funext i
  unfold matVec matrixMul
  calc
    finSum (fun j=>(finSum (fun k=>A i k*B k j))*v j) =
        finSum (fun j=>finSum (fun k=>A i k*(B k j*v j))) := by
      congr
      funext j
      have H := finSum_scale (v j) (fun k=>A i k*B k j)
      rw [AwgnFieldToolkit.mul_comm (finSum (fun k=>A i k*B k j)) (v j),←H]
      congr
      funext k
      grind
    _ = finSum (fun k=>finSum (fun j=>A i k*(B k j*v j))) := finSum_swap _
    _ = finSum (fun k=>A i k*finSum (fun j=>B k j*v j)) := by
      congr
      funext k
      rw [finSum_scale]

theorem matVec_basis_entry {n : Nat} (A : Fin n→Fin n→R) (i j : Fin n) :
    matVec A (basisVec j) i=A i j := by
  unfold matVec
  have E : (fun k=>A i k*basisVec j k) = fun k=>if k=j then A i k else 0 := by
    funext k
    by_cases h : k=j
    · simp [basisVec,h] <;> grind
    · simp [basisVec,h,AwgnFieldToolkit.mul_zero]
  rw [E,finSum_single]

theorem left_inverse_product_eye {n : Nat} (A B : Fin n→Fin n→R)
    (h : ∀v,matVec B (matVec A v)=v) : matrixMul B A=eye n := by
  funext i j
  have H := congrFun (h (basisVec j)) i
  rw [←matrix_mul_matVec,matVec_basis_entry] at H
  change (matrixMul B A) i j=_
  rw [H]
  unfold basisVec eye
  by_cases E : i=j <;> simp [E]

theorem limit_matrixMul_fixed_left {n : Nat} (A : Nat→Fin n→Fin n→R)
    (A0 B : Fin n→Fin n→R)
    (h : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j)) :
    ∀ i j, RealConverges (fun t=>matrixMul B (A t) i j) (matrixMul B A0 i j) := by
  intro i j
  unfold matrixMul
  apply limit_finSum
  intro r
  exact limit_mul _ _ _ _ (limit_const (B i r)) (h r j)

theorem limit_invertibility_stable {n : Nat} (A : Nat→Fin n→Fin n→R)
    (A0 B : Fin n→Fin n→R)
    (h : ∀ i j, RealConverges (fun t=>A t i j) (A0 i j))
    (hinv : ∀ v, matVec B (matVec A0 v)=v) :
    ∃ N, ∀ t, N≤t → ∀ v, (∀ i,matVec (A t) v i=0) → ∀ i,v i=0 := by
  let δ : R := 1/((n:R)+1)
  have Hn : 0≤(n:R) := by
    change ofRat 0 ≤ ofRat (n:Rat)
    apply (rat_le_iff 0 (n:Rat)).mpr
    exact_mod_cast Nat.zero_le n
  have he : 0 < (n:R)+1 := by grind
  have neq : (n:R)+1 ≠0 := by grind
  have hdE : δ*((n:R)+1)=1 := AwgnFieldToolkit.div_mul_cancel neq
  have hd : 0<δ := by
    by_cases hd : 0<δ
    · exact hd
    have Hδ : δ≤0 := by grind
    have hc := AwgnFieldToolkit.mul_le_mul_of_nonneg_right Hδ (AwgnFieldToolkit.le_of_lt he)
    rw [hdE,AwgnFieldToolkit.zero_mul] at hc
    grind
  have hcrit : (n:R)*δ<1 := by grind
  have E := left_inverse_product_eye A0 B hinv
  have H : ∀ i j, RealConverges (fun t=>matrixMul B (A t) i j) (eye n i j) := by
    intro i j
    rw [←E]
    exact limit_matrixMul_fixed_left A A0 B h i j
  have U : ∃ N, ∀ t, N≤t → ∀ i j,
      -(δ)≤matrixMul B (A t) i j-eye n i j ∧ matrixMul B (A t) i j-eye n i j≤δ := by
    apply AwgnCompletion.cofinite_all_coordinates
    intro i
    apply AwgnCompletion.cofinite_all_coordinates
    intro j
    obtain ⟨N,H⟩ := H i j δ hd
    refine ⟨N,?_⟩
    intro t ht
    have HH := H t ht
    grind
  obtain ⟨N,HN⟩ := U
  refine ⟨N,?_⟩
  intro t ht v hv i
  have H0 : ∀ j, matVec (matrixMul B (A t)) v j=0 := by
    intro j
    rw [matrix_mul_matVec]
    change finSum (fun k=>B j k * matVec (A t) v k)=0
    simp [hv,AwgnFieldToolkit.mul_zero,finSum_zero]
  exact near_identity_no_kernel _ δ hcrit (HN t ht) v H0 i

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
