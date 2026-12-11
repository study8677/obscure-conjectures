import OrderedFieldDimension
import OrderedFieldTensorSum

namespace AwgnFieldProjection

noncomputable section
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

def codeGram {m d : Nat} (V : Fin m → Fin d → F) (i j : Fin m) : F :=
  dot (V i) (V j)

theorem codeGram_symm {m d : Nat} (V : Fin m → Fin d → F) (i j : Fin m) :
    codeGram V i j=codeGram V j i := dot_comm _ _

theorem dot_zero_right {d : Nat} (v : Fin d → F) : dot v (fun _=>0)=0 := by
  simp [dot,AwgnFieldToolkit.mul_zero,finSum_zero]

theorem dot_self_eq_zero {d : Nat} (v : Fin d → F) (h : dot v v=0) :
    ∀ i, v i=0 := by
  intro i
  by_cases hi : v i=0
  · exact hi
  have hpos : 0<v i*v i := by
    rcases AwgnFieldToolkit.le_total (a:=0) (b:=v i) with h0 | h0
    · have hp := AwgnFieldToolkit.lt_of_le_ne h0 (Ne.symm hi)
      exact AwgnFieldToolkit.mul_pos hp hp
    · have hp : 0< -v i := by grind
      have h0 := AwgnFieldToolkit.mul_pos hp hp
      grind
  have hnon : ∀ i, 0≤v i*v i := by
    intro j
    rcases AwgnFieldToolkit.le_total (a:=0) (b:=v j) with hj|hj
    · exact AwgnFieldToolkit.mul_nonneg hj hj
    · have H := AwgnFieldToolkit.mul_nonneg (a:= -v j) (b:= -v j) (by grind) (by grind)
      grind
  have H := finSum_lt_one (fun _=>0) (fun j=>v j*v j) i hnon hpos
  rw [finSum_zero] at H
  change 0<dot v v at H
  rw [h] at H
  grind

theorem codeGram_matVec {m d : Nat} (V : Fin m → Fin d → F) (c : Fin m → F) (i : Fin m) :
    matVec (codeGram V) c i = dot (V i) (coordinates V c) := by
  rw [dot_coordinates]
  unfold matVec codeGram
  congr
  funext j
  exact AwgnFieldToolkit.mul_comm _ _

theorem codeGram_quadratic {m d : Nat} (V : Fin m → Fin d → F) (c : Fin m → F) :
    bilateral (codeGram V) c c = dot (coordinates V c) (coordinates V c) := by
  rw [dot_coordinates V c (coordinates V c)]
  unfold bilateral dot
  congr
  funext i
  rw [codeGram_matVec]
  have H := dot_comm (V i) (coordinates V c)
  unfold dot at H ⊢
  rw [H]

theorem codeGram_psd {m d : Nat} (V : Fin m → Fin d → F) (c : Fin m → F) :
    0 ≤ bilateral (codeGram V) c c := by
  rw [codeGram_quadratic]
  exact dot_self_nonneg _

theorem codeGram_kernel_iff {m d : Nat} (V : Fin m → Fin d → F) (c : Fin m → F) :
    (∀ i, matVec (codeGram V) c i=0) ↔ (∀ j, coordinates V c j=0) := by
  constructor
  · intro h
    have hd : dot (coordinates V c) (coordinates V c)=0 := by
      rw [←codeGram_quadratic]
      unfold bilateral dot
      simp [h,AwgnFieldToolkit.mul_zero,finSum_zero]
    exact dot_self_eq_zero _ hd
  · intro h i
    rw [codeGram_matVec]
    have hf : coordinates V c=fun _=>0 := funext h
    rw [hf,dot_zero_right]

theorem independent_or_kernel {m d : Nat} (V : Fin m → Fin d → F) :
    CoordinateIndependent V ∨
      ∃ c : Fin m→F, (∃ i, c i≠0) ∧ (∀ j, coordinates V c j=0) := by
  classical
  by_cases H : CoordinateIndependent V
  · exact Or.inl H
  · right
    unfold CoordinateIndependent at H
    obtain ⟨c,hc⟩ := Classical.not_forall.mp H
    by_cases hv : ∀ j, coordinates V c j=0
    · have hnc : ¬∀ i, c i=0 := by
        intro hd
        exact hc (fun _=>hd)
      obtain ⟨i,hi⟩ := Classical.not_forall.mp hnc
      exact ⟨c,⟨i,hi⟩,hv⟩
    · exfalso
      apply hc
      intro h
      exact False.elim (hv h)

theorem sublist_tail_independent {m d : Nat} (V : Fin (m+1) → Fin d → F)
    (u : Fin (m+1)→F) (h0 : u 0≠0)
    (h : ∀ c, (∀ j, coordinates V c j=0) → ∃ scale:F, ∀ i, c i=scale*u i) :
    CoordinateIndependent (fun i : Fin m => V i.succ) := by
  intro c hc i
  let q : Fin (m+1)→F := Fin.cases 0 c
  have hq : ∀ j, coordinates V q j=0 := by
    intro j
    unfold coordinates
    rw [finSum_succ]
    change 0*V 0 j + finSum (fun i=>c i * V i.succ j)=0
    rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add,hc j]
  obtain ⟨scale,H⟩ := h q hq
  have hz := H 0
  change 0=scale*u 0 at hz
  have hscale : scale=0 := by
    have hi : u 0*(u 0)⁻¹=1 := by grind
    grind
  have hi := H i.succ
  change c i=scale*u i.succ at hi
  rw [hscale,AwgnFieldToolkit.zero_mul] at hi
  exact hi

theorem connected_nonpositive_block {m d : Nat} (V : Fin (m+1) → Fin d → F)
    (hz : ∀ i j, i≠j → dot (V i) (V j)≤0)
    (conn : ∀ i j, Walk (codeGram V) i j) :
    CoordinateIndependent V ∨
      ∃ u : Fin (m+1)→F,
        (∀ i, 0<u i) ∧ (∀ j, coordinates V u j=0) ∧
        (∀ c, (∀ j, coordinates V c j=0) → ∃ scale:F, ∀ i, c i=scale*u i) ∧
        CoordinateIndependent (fun i : Fin m => V i.succ) := by
  classical
  rcases independent_or_kernel V with h | ⟨c,hn,hc⟩
  · exact Or.inl h
  let G := codeGram V
  have hk := (codeGram_kernel_iff V c).mpr hc
  obtain ⟨H,P⟩ := positive_kernel_of_singular_connected G c
    (codeGram_symm V) (codeGram_psd V) hz conn hk hn
  let u := absVec c
  have H0 : ∀ c, (∀ j,coordinates V c j=0) → ∃ scale:F, ∀ i,c i=scale*u i := by
    intro a ha
    exact connected_kernel_unique_of_positive G u a hz conn P H
      ((codeGram_kernel_iff V a).mpr ha) 0
  have hu : u 0≠0 := by have hp := P 0; grind
  exact Or.inr ⟨u,P,(codeGram_kernel_iff V u).mp H,H0,sublist_tail_independent V u hu H0⟩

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
