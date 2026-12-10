import AWGNCoordinateSize

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank countSites finSum finSum_le finSum_scale finSum_nonneg
  dot dot_comm dot_coordinates dot_sub coordinates)
local notation "R" => RatCompletion

theorem coord_dot_size_bound {d : Nat} (x y : Fin d→R) :
    -(coordSize x*coordSize y)≤dot x y ∧ dot x y≤coordSize x*coordSize y := by
  have T i := real_mul_cap (x i) (y i) (realAbs (x i)) (coordSize y)
    ⟨(realAbs_bounds (x i)).2.1,(realAbs_bounds (x i)).2.2⟩ (coord_size_contains y i)
  have E : finSum (fun i=>realAbs (x i)*coordSize y)=coordSize x*coordSize y := by
    have H : (fun i=>realAbs (x i)*coordSize y)=(fun i=>coordSize y*realAbs (x i)) := by
      funext i
      exact AwgnFieldToolkit.mul_comm _ _
    rw [H,finSum_scale]
    exact AwgnFieldToolkit.mul_comm _ _
  constructor
  · calc
      _ = finSum (fun i => -(realAbs (x i)*coordSize y)) := by
        rw [show (fun i => -(realAbs (x i)*coordSize y)) =
          (fun i=>(-1:R)*(realAbs (x i)*coordSize y)) from funext (fun i=>by grind),finSum_scale,E]
        grind
      _ ≤ _ := finSum_le _ _ (fun i=>(T i).1)
  · rw [←E]
    exact finSum_le _ _ (fun i=>(T i).2)

theorem centroid_dot_cap {m d : Nat} (X : Fin m→Fin d→R) (w : Fin m→R) (y : Fin d→R)
    (U : R) (hw : finSum w=1) (hp : ∀ i,0≤w i) (h : ∀ i,dot (X i) y≤U) :
    dot (coordinates X w) y≤U := by
  rw [dot_comm,dot_coordinates]
  have H : finSum (fun i=>w i*dot y (X i))≤finSum (fun i=>U*w i) := by
    apply finSum_le
    intro i
    rw [dot_comm y (X i),AwgnFieldToolkit.mul_comm (w i)]
    exact AwgnFieldToolkit.mul_le_mul_of_nonneg_right (h i) (hp i)
  rw [finSum_scale,hw] at H
  grind

theorem cross_centroid_dot_cap {m n d : Nat} (X : Fin m→Fin d→R) (Y : Fin n→Fin d→R)
    (w : Fin m→R) (v : Fin n→R) (U : R)
    (hw : finSum w=1) (hv : finSum v=1) (hw0 : ∀ i,0≤w i) (hv0 : ∀ j,0≤v j)
    (h : ∀ i j,dot (X i) (Y j)≤U) :
    dot (coordinates X w) (coordinates Y v)≤U := by
  rw [dot_comm]
  exact centroid_dot_cap Y v _ U hv hv0 (fun j=>by
    rw [dot_comm]
    exact centroid_dot_cap X w _ U hw hw0 (fun i=>h i j))

theorem centroid_difference_input_box {m d : Nat} (Y : Fin m→Fin d→R)
    (w : Fin m→R) (x : Fin d→R) (U c M : R)
    (hw : finSum w=1) (hc : 0<c)
    (h : ∀ j,c≤w j ∧ dot x (Y j)≤U) (hMb : coordSize (coordinates Y w)≤M)
    (i j : Fin m) :
    -((U+M*coordSize x)/c)≤dot x (fun a=>Y i a-Y j a) ∧
      dot x (fun a=>Y i a-Y j a)≤(U+M*coordSize x)/c := by
  have E : finSum (fun j=>w j*dot x (Y j))=dot x (coordinates Y w) :=
    (dot_coordinates _ _ _).symm
  obtain ⟨l,r⟩ := weighted_difference_bounds w (fun j=>dot x (Y j)) U c hw
    (AwgnFieldToolkit.le_of_lt hc) h i j
  rw [E] at l r
  have H := (coord_dot_size_bound x (coordinates Y w)).1
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hMb (coord_size_nonnegative x)
  have hc' : c≠0 := by grind
  have E2 : ((U+M*coordSize x)/c)*c=U+M*coordSize x := AwgnFieldToolkit.div_mul_cancel hc'
  rw [dot_sub]
  constructor
  · by_cases N : -((U+M*coordSize x)/c)≤dot x (Y i)-dot x (Y j)
    · exact N
    · exfalso
      have T := AwgnFieldToolkit.mul_pos hc
        (show 0< -((U+M*coordSize x)/c) - (dot x (Y i)-dot x (Y j)) by grind)
      grind
  · by_cases N : dot x (Y i)-dot x (Y j)≤(U+M*coordSize x)/c
    · exact N
    · exfalso
      have T := AwgnFieldToolkit.mul_pos hc
        (show 0< (dot x (Y i)-dot x (Y j)) - ((U+M*coordSize x)/c) by grind)
      grind

theorem all_differences_come_from_centroid_blocks {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (Y : Fin m→Fin d→R)
    (i : Fin (countSites C.singularTails)) :
    ∃ B∈centroidBlocks C,∃ j : Fin B.n,
      diffVector C Y i=fun a=>Y (B.ix j.succ) a-Y (B.ix 0) a := by
  induction C with
  | nil => exact Fin.elim0 i
  | @cons B L ix hx rest K C ih =>
    cases K with
    | regular => exact ih i
    | @singular n U q hp hm hd hu ht =>
      let A : CentroidBlock m := ⟨n,ix,q⟩
      let D : Fin n→Fin d→R := fun j a=>Y (ix j.succ) a-Y (ix 0) a
      change ∃ B∈A::centroidBlocks C,∃ j : Fin B.n,
        AwgnFieldProjection.joinVectors D (diffVector C Y) i=fun a=>Y (B.ix j.succ) a-Y (B.ix 0) a
      refine Fin.addCases (fun j : Fin n=>?_) (fun j=>?_) i
      · refine ⟨A,List.mem_cons_self,j,?_⟩
        simp only [AwgnFieldProjection.BlockRank.kept,AwgnFieldProjection.joinVectors,Fin.addCases_left,D,A]
      · obtain ⟨B,hB,k,hk⟩ := ih j
        exact ⟨B,List.mem_cons_of_mem _ hB,k,by
          simpa only [AwgnFieldProjection.BlockRank.kept,AwgnFieldProjection.joinVectors,Fin.addCases_right] using hk⟩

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
