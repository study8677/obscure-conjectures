import AWGNAugmentedSpan

namespace AwgnCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent independent_or_kernel ambient_dimension_bound
  dot dot_comm dot_self_nonneg dot_self_eq_zero finSum)
local notation "R" => RatCompletion

theorem orthogonal_nonzero_vector_codim_one {n : Nat} (W : Fin n→Fin (n+1)→R) :
    ∃ z : Fin (n+1)→R,(∃ i,z i≠0) ∧ ∀ i,dot (W i) z=0 := by
  let T : Fin (n+1)→Fin n→R := fun j i=>W i j
  rcases independent_or_kernel T with h | ⟨z,hz,hK⟩
  · have H := ambient_dimension_bound T h
    omega
  · refine ⟨z,hz,fun i=>?_⟩
    have E : dot (W i) z = coordinates T z i := dot_comm _ _
    rw [E,hK]

theorem one_vector_independent {d : Nat} (z : Fin d→R) (hz : ∃ i,z i≠0) :
    CoordinateIndependent (fun (_ : Fin 1)=>z) := by
  intro c hc i
  obtain ⟨j,hj⟩ := hz
  have H := hc j
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size] at H
  have E : i=0 := by apply Fin.ext; omega
  rw [E]
  grind

theorem orthogonal_line_spans {n : Nat} (W : Fin n→Fin (n+1)→R)
    (hW : CoordinateIndependent W) (z x : Fin (n+1)→R)
    (hz : ∃ i,z i≠0) (hzo : ∀ i,dot (W i) z=0)
    (hxo : ∀ i,dot (W i) x=0) :
    ∃ δ:R,∀ i,x i=δ*z i := by
  have aux {a b d : Nat} (h : d=a+b)
      (A : Fin a→Fin d→R) (Z : Fin b→Fin d→R)
      (iA : CoordinateIndependent A) (iZ : CoordinateIndependent Z)
      (o : ∀ i j,dot (A i) (Z j)=0) (x : Fin d→R) (hx : ∀ j,dot (Z j) x=0) :
      ∃ c,coordinates A c=x := by
    subst d
    exact complement_basis_spans A Z iA iZ o x hx
  obtain ⟨c,hc⟩ := aux (show n+1=1+n by omega) (fun (_ : Fin 1)=>z) W
    (one_vector_independent z hz) hW (fun _ j=>(dot_comm _ _).trans (hzo j)) x hxo
  refine ⟨c 0,fun i=>?_⟩
  have H := congrFun hc i
  unfold coordinates at H
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size] at H
  grind

theorem moving_normal_exists {n : Nat} (W : Nat→Fin n→Fin (n+1)→R)
    (W0 : Fin n→Fin (n+1)→R) (h0 : CoordinateIndependent W0)
    (hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) :
    ∃ z : Nat→Fin (n+1)→R,∃ z0 : Fin (n+1)→R,
      (∃ j,z0 j≠0) ∧ (∀ j,RealConverges (fun t=>z t j) (z0 j)) ∧
      ∃ N,∀ t,N≤t→(∀ i,dot (W t i) (z t)=0) ∧
        0<dot (z t) (z t) ∧ ∀ x,(∀ i,dot (W t i) x=0) → ∃ δ:R,∀ j,x j=δ*z t j := by
  obtain ⟨z0,hn,hzo⟩ := orthogonal_nonzero_vector_codim_one W0
  let z := movingResidual W (fun _=>z0)
  have hl := moving_residual_limit W W0 (fun _=>z0) z0 h0 hW
    (fun j=>limit_const (z0 j)) hzo
  have hl' : ∀ j,RealConverges (fun t=>z t j) (z0 j) := hl
  obtain ⟨N,hN⟩ := moving_residual_eventually_orthogonal W W0 h0 hW
  obtain ⟨K,hK⟩ := moving_independent_eventually W W0 h0 hW
  have hp0 : 0<dot z0 z0 := by
    have H := dot_self_nonneg z0
    by_cases E : dot z0 z0=0
    · obtain ⟨i,hi⟩ := hn
      exact False.elim (hi (dot_self_eq_zero z0 E i))
    · grind
  have hh : RealConverges (fun t=>dot (z t) (z t)) (dot z0 z0) :=
    limit_dot _ _ _ _ hl' hl'
  obtain ⟨J,hJ⟩ := hh (dot z0 z0) hp0
  refine ⟨z,z0,hn,hl',N+K+J,fun t ht=>?_⟩
  have ho : ∀ i,dot (W t i) (z t)=0 := hN t (by omega) _
  have hp : 0<dot (z t) (z t) := by have H := hJ t (by omega);grind
  have hne : ∃ i,z t i≠0 := by
    by_cases H : ∃ i,z t i≠0
    · exact H
    exfalso
    have E : z t=fun _=>0 := by funext i;grind
    rw [E,AwgnFieldProjection.dot_zero_right] at hp
    grind
  exact ⟨ho,hp,fun x hx=>orthogonal_line_spans (W t) (hK t (by omega)) (z t) x hne ho hx⟩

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
