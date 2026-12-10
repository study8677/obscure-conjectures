import AWGNOrderedEnergyOptimum

namespace AwgnCompletion
open AwgnFieldProjection (dot)
local notation "R" => RatCompletion

theorem strictly_negative_unit_code_rank {m d : Nat} (X : Fin (m+1)→Fin d→R)
    (h : ∀ i j,i≠j→dot (X i) (X j)<0) :
    m≤d := by
  let G := AwgnFieldProjection.codeGram X
  have hc : ∀ i j,AwgnFieldProjection.Walk G i j := by
    intro i j
    by_cases H : i=j
    · subst j
      exact AwgnFieldProjection.Walk.zero
    · exact AwgnFieldProjection.Walk.step AwgnFieldProjection.Walk.zero H (h i j H)
  have hn := AwgnFieldProjection.connected_nonpositive_block X
    (fun i j ne=>AwgnFieldToolkit.le_of_lt (h i j ne)) hc
  rcases hn with hx | ⟨q,hq,hd,hn,hi⟩
  · have H := AwgnFieldProjection.ambient_dimension_bound X hx
    omega
  · exact AwgnFieldProjection.ambient_dimension_bound _ hi

theorem large_unit_code_has_nonnegative_pair {m d : Nat} (h : d+1<m)
    (X : Fin m→Fin d→R) :
    ∃ i j,i≠j ∧ 0≤dot (X i) (X j) := by
  classical
  by_cases H : ∃ i j,i≠j ∧ 0≤dot (X i) (X j)
  · exact H
  · exfalso
    have neg i j (ne : i≠j) : dot (X i) (X j)<0 := by
      by_cases LT : dot (X i) (X j)<0
      · exact LT
      · exfalso; exact H ⟨i,j,ne,by grind⟩
    cases m with
    | zero => omega
    | succ m =>
      have J := strictly_negative_unit_code_rank X neg
      omega

theorem stereo_zero_equals_base {d : Nat} (e : Fin d→R) :
    stereoUnit e (fun _=>0)=e := by
  funext j
  unfold stereoUnit
  rw [AwgnFieldProjection.dot_zero_right]
  grind

theorem zero_shift_code_offdiag (k g : Nat) (i j : Fin ((k+k)+g)) (ne : i≠j) :
    dot (squareFreeUpperCode k g 0 i) (squareFreeUpperCode k g 0 j)≤0 := by
  have common0 : commonShift (k:=k) (g:=g) 0 = fun _=>0 := by
    funext j;unfold commonShift;grind
  have sing0 v : singletonShift (k:=k) (g:=g) 0 v = fun _=>0 := by
    funext j; unfold singletonShift; rw [common0]; grind
  revert ne
  refine Fin.addCases (fun x=>?_) (fun x=>?_) i
  · refine Fin.addCases (fun y=>?_) (fun y=>?_) j
    · intro ne
      simp only [squareFreeUpperCode,Fin.addCases_left,common0,stereo_zero_equals_base,binary_axis_dot]
      have H : x≠y := fun e=>ne (congrArg (Fin.castAdd g) e)
      simp only [H,ite_false]
      split <;> grind
    · intro ne
      simp only [squareFreeUpperCode,Fin.addCases_left,Fin.addCases_right,common0,sing0,
        stereo_zero_equals_base,(binary_mask_and_extra x).2 y,AwgnFieldToolkit.le_refl]
  · refine Fin.addCases (fun y=>?_) (fun y=>?_) j
    · intro ne
      simp only [squareFreeUpperCode,Fin.addCases_left,Fin.addCases_right,common0,sing0,stereo_zero_equals_base]
      rw [AwgnFieldProjection.dot_comm,(binary_mask_and_extra y).2 x]
      exact AwgnFieldToolkit.le_refl
    · intro ne
      have H : x≠y := fun e=>ne (congrArg (Fin.natAdd (k+k)) e)
      simp only [squareFreeUpperCode,Fin.addCases_right,sing0,stereo_zero_equals_base,
        singleton_axis_dot,Ne.symm H,ite_false,AwgnFieldToolkit.le_refl]

theorem orthoplex_packing_is_zero (k g : Nat) (hk : 1<k) :
    (∀ X : Fin ((k+k)+g)→Fin (k+g)→R,(∀ i,dot (X i) (X i)=1)→
      ∃ i j,i≠j ∧ 0≤dot (X i) (X j)) ∧
    (∃ X : Fin ((k+k)+g)→Fin (k+g)→R,(∀ i,dot (X i) (X i)=1) ∧
      ∀ i j,i≠j→dot (X i) (X j)≤0) :=
  ⟨fun X _=>large_unit_code_has_nonnegative_pair (by omega) X,
    ⟨squareFreeUpperCode k g 0,square_free_upper_code_unit k g 0,zero_shift_code_offdiag k g⟩⟩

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
