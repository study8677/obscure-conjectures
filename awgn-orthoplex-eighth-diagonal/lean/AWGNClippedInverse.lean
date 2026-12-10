import AWGNZMatrixPositive

namespace AwgnCompletion
open AwgnFieldProjection (matVec dot basisVec)
local notation "R" => RatCompletion

noncomputable def eventualInverse {n : Nat} (A : Nat→Fin n→Fin n→R) :
    Nat→Fin n→Fin n→R := by
  classical
  exact fun t=>if h : TrivialKernel (A t) then matrixInverse (A t) h else eye n

theorem eventual_inverse_eq {n : Nat} (A : Nat→Fin n→Fin n→R) (t : Nat)
    (h : TrivialKernel (A t)) : eventualInverse A t=matrixInverse (A t) h := by
  unfold eventualInverse
  rw [dite_eq_left h]

theorem limit_eventual_inverse {n : Nat} (A : Nat→Fin n→Fin n→R)
    (A0 : Fin n→Fin n→R) (h0 : TrivialKernel A0)
    (hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j)) :
    ∀ i j,RealConverges (fun t=>eventualInverse A t i j) (matrixInverse A0 h0 i j) := by
  obtain ⟨N,hN⟩ := limit_invertibility_stable A A0 (matrixInverse A0 h0) hA
    (matrix_inverse_left A0 h0)
  intro i j
  apply limit_linear_solutions A (fun _=>basisVec j) (fun t k=>eventualInverse A t k j)
    A0 (basisVec j) (linearSolve A0 h0 (basisVec j)) hA
    (fun k=>limit_const (basisVec j k)) h0 (linearSolve_spec _ _ _)
  refine ⟨N,fun t ht=>?_⟩
  rw [eventual_inverse_eq A t (hN t ht)]
  exact linearSolve_spec _ _ _

theorem eventual_inverse_uniform_box {n : Nat} (A : Nat→Fin n→Fin n→R)
    (A0 : Fin n→Fin n→R) (h0 : TrivialKernel A0)
    (hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j)) :
    ∃ B:R, 0<B ∧ ∃ N, ∀ t,N≤t → ∀ i j,
      -B≤eventualInverse A t i j ∧ eventualInverse A t i j≤B := by
  have foldBox {d : Nat} (P : R→Nat→Fin d→Prop)
      (hm : ∀ B D t i,B≤D→P B t i→P D t i)
      (h : ∀ i,∃ B:R,0<B ∧ ∃ N,∀ t,N≤t → P B t i) :
      ∃ B:R,0<B ∧ ∃ N,∀ t,N≤t → ∀ i,P B t i := by
    induction d with
    | zero => exact ⟨1,by grind,0,fun _ _ i=>Fin.elim0 i⟩
    | succ d ih =>
      obtain ⟨B,hB,N,hN⟩ := h 0
      obtain ⟨D,hD,J,hJ⟩ := ih (fun B t i=>P B t i.succ)
        (fun B D t i=>hm B D t i.succ) (fun i=>h i.succ)
      refine ⟨B+D,by grind,max N J,fun t ht i=>?_⟩
      refine Fin.cases ?_ (fun i=>?_) i
      · exact hm B (B+D) t 0 (by grind) (hN t (Nat.le_trans (Nat.le_max_left N J) ht))
      · exact hm D (B+D) t i.succ (by grind) (hJ t (Nat.le_trans (Nat.le_max_right N J) ht) i)
  have widen (x B D : R) (h : B≤D) (hb : -B≤x ∧ x≤B) : -D≤x ∧ x≤D := by grind
  let P : R→Nat→Fin n→Fin n→Prop := fun B t i j=>
    -B≤eventualInverse A t i j ∧ eventualInverse A t i j≤B
  exact foldBox (fun B t i=>∀ j,P B t i j)
    (fun B D t i h hb j=>widen _ B D h (hb j))
    (fun i=>foldBox (fun B t j=>P B t i j)
      (fun B D t j h hb=>widen _ B D h hb)
      (fun j=>eventual_bound _ _ (limit_eventual_inverse A A0 h0 hA i j)))

noncomputable def clampZ {n : Nat} (A : Fin n→Fin n→R) : Fin n→Fin n→R := by
  classical
  exact fun i j=>if i=j ∨ A i j≤0 then A i j else 0

theorem clamp_z_nonpositive {n : Nat} (A : Fin n→Fin n→R) (i j : Fin n) (h : i≠j) :
    clampZ A i j≤0 := by
  unfold clampZ
  split <;> grind

theorem limit_clamp_z {n : Nat} (A : Nat→Fin n→Fin n→R) (A0 : Fin n→Fin n→R)
    (hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j))
    (hz : ∀ i j,i≠j→A0 i j≤0) :
    ∀ i j,RealConverges (fun t=>clampZ (A t) i j) (A0 i j) := by
  intro i j ε hε
  obtain ⟨N,hN⟩ := hA i j ε hε
  refine ⟨N,fun t ht=>?_⟩
  have H := hN t ht
  dsimp only at H ⊢
  unfold clampZ
  split
  · exact H
  · have Z := hz i j (by grind)
    grind

theorem clamp_z_scaled_gap {n : Nat} (A : Fin n→Fin n→R) (t C : R)
    (ht : 0≤t) (hC : 0≤C) (h : ∀ i j,i≠j → t*A i j≤C) :
    ∀ i j,-C≤t*(clampZ A i j-A i j) ∧ t*(clampZ A i j-A i j)≤C := by
  intro i j
  unfold clampZ
  split
  · grind
  · have H := h i j (by grind)
    have hA : 0≤A i j := by grind
    have hp := AwgnFieldToolkit.mul_nonneg ht hA
    grind

theorem stable_z_inverse_scaled_nonnegative {n : Nat}
    (A : Nat→Fin n→Fin n→R) (A0 : Fin n→Fin n→R) (s : Nat→R) (C : R)
    (h0 : TrivialKernel A0) (hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j))
    (hp : ∀ v, (∃ i,v i≠0) → 0<dot v (matVec A0 v))
    (hz : ∀ i j,i≠j→A0 i j≤0) (hC : 0≤C)
    (hs : ∀ t,0≤s t) (hsc : ∀ t i j,i≠j → s t*A t i j≤C) :
    ∃ D:R,0≤D ∧ ∃ N,∀ t,N≤t → ∀ i j,-D≤s t*eventualInverse A t i j := by
  let Z : Nat→Fin n→Fin n→R := fun t=>clampZ (A t)
  have hZ : ∀ i j,RealConverges (fun t=>Z t i j) (A0 i j) := limit_clamp_z A A0 hA hz
  obtain ⟨w,hw,hw0⟩ := pd_z_matrix_positive_barrier A0 h0 hp hz
  have hwZ : ∃ N,∀ t,N≤t → ∀ i,0<matVec (Z t) w i := by
    apply cofinite_all_coordinates
    intro i
    have H := limit_matVec Z (fun _=>w) A0 w hZ (fun i=>limit_const (w i)) i
    rw [hw0] at H
    obtain ⟨N,hN⟩ := H (1/2) (by grind)
    exact ⟨N,fun t ht=>by have J := hN t ht;grind⟩
  obtain ⟨Nw,hNw⟩ := hwZ
  let B0 := matrixInverse A0 h0
  have hleft := matrix_inverse_left A0 h0
  obtain ⟨Na,hNa⟩ := limit_invertibility_stable A A0 B0 hA hleft
  obtain ⟨Nz,hNz⟩ := limit_invertibility_stable Z A0 B0 hZ hleft
  obtain ⟨B,hB,Qa,hQa⟩ := eventual_inverse_uniform_box A A0 h0 hA
  obtain ⟨E,hE,Qz,hQz⟩ := eventual_inverse_uniform_box Z A0 h0 hZ
  let M := B+E
  let D : R := (n:R)*((n:R)*(M*C*M))
  have hn : 0≤(n:R) := by
    change ofRat 0 ≤ ofRat (n:Rat)
    apply (rat_le_iff 0 (n:Rat)).mpr
    exact_mod_cast Nat.zero_le n
  have hM : 0≤M := by dsimp [M];grind
  have hD : 0≤D := AwgnFieldToolkit.mul_nonneg hn (AwgnFieldToolkit.mul_nonneg hn
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hM hC) hM))
  refine ⟨D,hD,Nw+Na+Nz+Qa+Qz,?_⟩
  intro t ht i j
  have ka : TrivialKernel (A t) := hNa t (by omega)
  have kz : TrivialKernel (Z t) := hNz t (by omega)
  have hAb a b : -M≤matrixInverse (A t) ka a b ∧ matrixInverse (A t) ka a b≤M := by
    have H := hQa t (by omega) a b
    rw [eventual_inverse_eq A t ka] at H
    dsimp [M]; grind
  have hZb a b : -M≤matrixInverse (Z t) kz a b ∧ matrixInverse (Z t) kz a b≤M := by
    have H := hQz t (by omega) a b
    rw [eventual_inverse_eq Z t kz] at H
    dsimp [M]; grind
  have G := (inverse_difference_scaled_bound (A t) (Z t) ka kz (s t) M C hAb hZb
    (clamp_z_scaled_gap (A t) (s t) C (hs t) hC (hsc t)) i j).1
  have H := z_matrix_barrier_inverse_nonnegative (Z t) kz w
    (clamp_z_nonpositive (A t)) hw (hNw t (by omega)) i j
  have Hs := AwgnFieldToolkit.mul_nonneg (hs t) H
  rw [eventual_inverse_eq A t ka]
  change -D≤s t*(matrixInverse (A t) ka i j-matrixInverse (Z t) kz i j) at G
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
