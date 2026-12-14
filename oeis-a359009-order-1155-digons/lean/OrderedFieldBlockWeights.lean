import OrderedFieldCodeGram

namespace AwgnFieldProjection

noncomputable section
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

theorem unit_pair_min {d : Nat} (a b : Fin d→F)
    (ha : dot a a=1) (hb : dot b b=1) : -1≤dot a b := by
  have h := dot_self_nonneg (fun i=>a i+b i)
  have E : dot (fun i=>a i+b i) (fun i=>a i+b i) =
       dot a a+dot b a+(dot a b+dot b b) := by
    rw [dot_add_right, dot_comm (fun i=>a i+b i) a,
      dot_comm (fun i=>a i+b i) b, dot_add_right, dot_add_right, dot_comm a b]
  rw [E,ha,hb,dot_comm b a] at h
  grind

theorem positive_dependency_normalizes {m d : Nat} (V : Fin (m+1)→Fin d→F)
    (u : Fin (m+1)→F) (hu : ∀ i, 0<u i) (hdep : ∀ j, coordinates V u j=0) :
    ∃ q : Fin (m+1)→F, (∀ i, 0<q i) ∧ finSum q=1 ∧ ∀ j, coordinates V q j=0 := by
  let S := finSum u
  have hS : 0<S := by
    have H := finSum_lt_one (fun _=>0) u (0 : Fin (m+1))
      (fun i=>AwgnFieldToolkit.le_of_lt (hu i)) (hu 0)
    rwa [finSum_zero] at H
  have hn : S≠0 := by grind
  let q := fun i=> S⁻¹*u i
  refine ⟨q,?_,?_,?_⟩
  · intro i
    have hcancel : S⁻¹*S=1 := by grind
    have hi : (q i)*S=u i := by
      change S⁻¹*u i*S=u i
      grind
    by_cases hp : 0<q i
    · exact hp
    have hq : q i≤0 := by grind
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hq (AwgnFieldToolkit.le_of_lt hS)
    rw [hi,AwgnFieldToolkit.zero_mul] at H
    have ht := hu i
    grind
  · change finSum (fun i=> S⁻¹*u i)=1
    rw [finSum_scale]
    change S⁻¹*S=1
    grind
  · intro i
    change coordinates V (fun j=>S⁻¹*u j) i=0
    rw [coordinates_scale]
    change S⁻¹*coordinates V u i=0
    rw [hdep i,AwgnFieldToolkit.mul_zero]

theorem dependency_weight_cap {m d : Nat} (V : Fin m→Fin d→F) (q : Fin m→F)
    (hu : ∀ i, dot (V i) (V i)=1)
    (hp : ∀ i, 0≤q i) (hs : finSum q=1)
    (hdep : ∀ j, coordinates V q j=0) :
    ∀ i, 2*q i≤1 := by
  classical
  intro i
  have K := (codeGram_kernel_iff V q).mpr hdep i
  unfold matVec codeGram at K
  have H : ∀ j : Fin m, (if j=i then 2*q j else 0)-q j ≤ dot (V i) (V j)*q j := by
    intro j
    by_cases hej : j=i
    · subst j
      simp only [ite_true,hu]
      grind
    · simp only [hej,↓reduceIte]
      have B := unit_pair_min (V i) (V j) (hu i) (hu j)
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right B (hp j)
      grind
  have hh := finSum_le _ _ H
  rw [finSum_sub,finSum_single,hs,K] at hh
  grind

theorem connected_unit_block_has_bounded_dependency
    {m d : Nat} (V : Fin (m+1) → Fin d → F)
    (hu : ∀ i, dot (V i) (V i)=1)
    (hz : ∀ i j, i≠j → dot (V i) (V j)≤0)
    (conn : ∀ i j, Walk (codeGram V) i j) :
    CoordinateIndependent V ∨
      ∃ q : Fin (m+1)→F,
        (∀ i, 0<q i ∧ 2*q i≤1) ∧ finSum q=1 ∧ (∀ j, coordinates V q j=0) ∧
        CoordinateIndependent (fun i : Fin m => V i.succ) := by
  rcases connected_nonpositive_block V hz conn with h | ⟨u,hu',hdep,_,hI⟩
  · exact Or.inl h
  · obtain ⟨q,hq,hs,hd⟩ := positive_dependency_normalizes V u hu' hdep
    have hh := dependency_weight_cap V q hu (fun i=>AwgnFieldToolkit.le_of_lt (hq i)) hs hd
    exact Or.inr ⟨q,fun i=>⟨hq i,hh i⟩,hs,hd,hI⟩

end

end AwgnFieldProjection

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
