import AWGNSingletonDeletionScalar

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec finSum_succ)

theorem singleton_rotate_to_zero {d : Nat} (x : Fin (d+1)→R) (h : dot x x=1) :
    ∃ F : FixedOrthogonalMap (d+1),F.run x=basisVec 0 := by
  let b : Fin (d+1)→R := basisVec 0
  have H : dot b b=1 := by dsimp [b]; rw [basis_dot_eq_iff]; simp
  by_cases E : x=b
  · exact ⟨FixedOrthogonalMap.identity _,E⟩
  · obtain ⟨N,J⟩ := householder_maps_equal_norms x b (h.trans H.symm) E
    exact ⟨householderMap (fun j=>x j-b j) N,J⟩

theorem singleton_tail_dot {d : Nat} (x y : Fin (d+1)→R) :
    dot x y=x 0*y 0+dot (fun j=>x j.succ) (fun j=>y j.succ) := by
  unfold dot
  rw [finSum_succ]

/-- Remove the first site and its dimension in one step; rotate and
renormalize the orthogonal projections of the remaining sites. -/
theorem singleton_delete_normalized {m d : Nat}
    (X : Fin (m+1)→Fin (d+1)→R) (s K δ : R)
    (hu : ∀ i,dot (X i) (X i)=1)
    (hs : 0≤s) (hK : 0≤K) (hδ : 0≤δ) (hD : δ≤1/4)
    (cap : ∀ i j,i≠j→s*dot (X i) (X j)≤K)
    (tiny : ∀ i : Fin m,-δ≤dot (X i.succ) (X 0) ∧ dot (X i.succ) (X 0)≤δ) :
    ∃ Y : Fin m→Fin d→R,(∀ i,dot (Y i) (Y i)=1) ∧
      ∀ i j,i≠j→s*dot (Y i) (Y j)≤s*dot (X i.succ) (X j.succ)+7*K*δ := by
  classical
  obtain ⟨F,F0⟩ := singleton_rotate_to_zero (X 0) (hu 0)
  let U := fun i : Fin m=>F.run (X i.succ)
  let a := fun i : Fin m=>U i 0
  let Z := fun i : Fin m => fun j : Fin d=>U i j.succ
  have ad i : a i=dot (X i.succ) (X 0) := by
    have E := F.dot_preserve (X i.succ) (X 0)
    rw [F0,basis_dot] at E
    exact E
  have norm i : dot (Z i) (Z i)=1-a i*a i := by
    have E := (F.dot_preserve (X i.succ) (X i.succ)).trans (hu i.succ)
    change dot (U i) (U i)=1 at E
    rw [singleton_tail_dot] at E
    change a i*a i+dot (Z i) (Z i)=1 at E
    grind
  have existsNorm i : ∃ u : R,0≤u ∧ u*u=1-a i*a i := by
    have H := AwgnFieldProjection.dot_self_nonneg (Z i)
    rw [norm] at H
    obtain ⟨u,hu,E⟩ := nonnegative_real_is_square (1-a i*a i) H
    exact ⟨u,hu,by grind⟩
  let u := fun i=>Classical.choose (existsNorm i)
  have u0 i : 0≤u i := (Classical.choose_spec (existsNorm i)).1
  have u2 i : u i*u i=1-a i*a i := (Classical.choose_spec (existsNorm i)).2
  have close i := singleton_tail_norm_close δ (a i) (u i) hδ (by grind)
    (by simpa only [ad] using tiny i) (u0 i) (u2 i)
  let Y := fun i j=>Z i j/u i
  have EQ i : (fun j=>u i*Y i j)=Z i := by
    funext j
    have H := AwgnFieldToolkit.div_mul_cancel (a:=Z i j) (show u i≠0 by have C:=close i;grind)
    dsimp [Y]
    grind
  have rel i j : dot (Z i) (Z j)=(u i*u j)*dot (Y i) (Y j) := by
    rw [←EQ i,←EQ j,dot_scale_left_real,dot_scale_right_real]
    grind
  refine ⟨Y,fun i=>?_,fun i j ij=>?_⟩
  · have R := rel i i
    have Q := norm i
    have S := u2 i
    have p := AwgnFieldToolkit.mul_pos (close i).1 (close i).1
    have C : (u i*u i)*(dot (Y i) (Y i)-1)=0 := by grind
    grind
  · have E := F.dot_preserve (X i.succ) (X j.succ)
    change dot (U i) (U j)=_ at E
    rw [singleton_tail_dot] at E
    change a i*a j+dot (Z i) (Z j)=dot (X i.succ) (X j.succ) at E
    have A := cap i.succ 0 (Fin.succ_ne_zero i)
    have B := cap j.succ 0 (Fin.succ_ne_zero j)
    have E' := congrArg (fun t : R=>s*t) E
    rw [rel i j] at E'
    apply singleton_normalized_score_upper s K δ (a i) (a j) (u i) (u j) _ _ hs hK hδ hD
      (by simpa only [ad] using tiny i) (by simpa only [ad] using tiny j)
      (by rwa [ad]) (by rwa [ad]) (u0 i) (u0 j) (u2 i) (u2 j)
      (cap i.succ j.succ (fun H=>ij (Fin.succ_inj.mp H)))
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
