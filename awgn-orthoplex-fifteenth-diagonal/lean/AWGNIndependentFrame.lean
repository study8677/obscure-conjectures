import AWGNBoundedWeightedNormality

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates CoordinateIndependent
  finSum finSum_succ finSum_zero_size finSum_partition)

theorem append_last_coordinates {m d : Nat} (A : Fin (m+1)→Fin d→R)
    (c : Fin m→R) (a : R) (j : Fin d) :
    coordinates A (Fin.addCases (motive:=fun _=>R) c (fun _ : Fin 1=>a)) j =
      coordinates (fun i=>A (Fin.castAdd 1 i)) c j+a*A (Fin.natAdd m (0:Fin 1)) j := by
  unfold coordinates
  rw [finSum_partition]
  simp only [Fin.addCases_left,Fin.addCases_right]
  rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]

theorem coordinates_negative_real {m d : Nat} (A : Fin m→Fin d→R) (c : Fin m→R) (j : Fin d) :
    coordinates A (fun i=> -c i) j= -coordinates A c j := by
  have E : (fun i=> -c i)=(fun i=>(-1:R)*c i) := by funext i;grind
  rw [E,AwgnFieldProjection.coordinates_scale]
  grind

/-- Gram–Schmidt over the project's real completion: orthonormal rows are
linear combinations of the original independent rows. Only this direction
of span inclusion is needed to transport every normal vector. -/
theorem orthonormal_rows_in_independent_span {m d : Nat}
    (A : Fin m→Fin d→R) (h : CoordinateIndependent A) :
    ∃ B : Fin m→Fin d→R,(∀ i,dot (B i) (B i)=1) ∧
      (∀ i j,i≠j→dot (B i) (B j)=0) ∧
      (∀ i,∃ c : Fin m→R,B i=coordinates A c) := by
  induction m with
  | zero => exact ⟨A,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ m ih =>
    let P := fun i : Fin m=>A (Fin.castAdd 1 i)
    let a := A (Fin.natAdd m (0:Fin 1))
    have pind : CoordinateIndependent P := by
      intro c H i
      let ca := Fin.addCases (motive:=fun _=>R) c (fun _ : Fin 1=>0)
      have D j : coordinates A ca j=0 := by
        change coordinates A (Fin.addCases (motive:=fun _=>R) c (fun _ : Fin 1=>0)) j=0
        rw [append_last_coordinates]
        change coordinates P c j+0*a j=0
        have E : coordinates P c j=0 := H j
        rw [E]
        grind
      have E := h ca D (Fin.castAdd 1 i)
      simpa only [ca,Fin.addCases_left] using E
    obtain ⟨B,bn,bo,bs⟩ := ih P pind
    let c := projectionCoefficients P pind a
    let z := orthogonalResidual P pind a
    have z0 : z≠fun _=>0 := by
      intro H
      let ca := Fin.addCases (motive:=fun _=>R) c (fun _ : Fin 1=> -1)
      have D j : coordinates A ca j=0 := by
        have F := congrFun H j
        change a j-coordinates P c j=0 at F
        change coordinates A (Fin.addCases (motive:=fun _=>R) c (fun _ : Fin 1=> -1)) j=0
        rw [append_last_coordinates]
        change coordinates P c j+(-1:R)*a j=0
        grind
      have E := h ca D (Fin.natAdd m (0:Fin 1))
      have F : (-1:R)=0 := by simpa only [ca,Fin.addCases_right] using E
      grind
    have pos : 0<dot z z := by
      have P := AwgnFieldProjection.dot_self_nonneg z
      by_cases H : dot z z=0
      · exact False.elim (z0 (funext (AwgnFieldProjection.dot_self_eq_zero z H)))
      · grind
    obtain ⟨u,u0,U⟩ := nonnegative_real_is_square (dot z z) (AwgnFieldToolkit.le_of_lt pos)
    have up : 0<u := by
      by_cases E : u=0
      · rw [E] at U
        grind
      · grind
    let e := fun j=> (1/u)*z j
    have en : dot e e=1 := by
      dsimp [e]
      rw [dot_scale_left_real,dot_scale_right_real,←U]
      have H := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show u≠0 by grind)
      grind
    have eo (i : Fin m) : dot (B i) e=0 := by
      obtain ⟨w,E⟩ := bs i
      rw [E,dot_comm,dot_coordinates]
      have H (j : Fin m) : dot e (P j)=0 := by
        dsimp [e]
        rw [dot_scale_left_real,dot_comm z,orthogonal_residual_spec P pind a]
        grind
      simp only [H,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
    let C := Fin.addCases (motive:=fun _=>Fin d→R) B (fun _ : Fin 1=>e)
    refine ⟨C,?_,?_,?_⟩
    · intro i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · simpa only [C,Fin.addCases_left] using bn j
      · simpa only [C,Fin.addCases_right] using en
    · intro i j H
      refine Fin.addCases (motive:=fun i=>i≠j→dot (C i) (C j)=0) (fun x=>?_) (fun x=>?_) i H
      · refine Fin.addCases (motive:=fun j=>Fin.castAdd 1 x≠j→dot (C (Fin.castAdd 1 x)) (C j)=0)
          (fun y ne=>?_) (fun y _=>?_) j
        · simpa only [C,Fin.addCases_left] using bo x y (fun E=>ne (congrArg (Fin.castAdd 1) E))
        · simpa only [C,Fin.addCases_left,Fin.addCases_right] using eo x
      · refine Fin.addCases (motive:=fun j=>Fin.natAdd m x≠j→dot (C (Fin.natAdd m x)) (C j)=0)
          (fun y _=>?_) (fun y ne=>?_) j
        · simpa only [C,Fin.addCases_left,Fin.addCases_right,dot_comm e] using eo y
        · have x0 : x=0 := by omega
          have y0 : y=0 := by omega
          exact False.elim (ne (congrArg (Fin.natAdd m) (x0.trans y0.symm)))
    · intro i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · obtain ⟨w,E⟩ := bs j
        refine ⟨Fin.addCases w (fun _ : Fin 1=>0),?_⟩
        funext l
        dsimp only [C]
        rw [Fin.addCases_left,append_last_coordinates]
        have H := congrFun E l
        change B j l=coordinates P w l+0*a l
        rw [H]
        grind
      · let ca := Fin.addCases (motive:=fun _=>R) (fun i=> -c i) (fun _ : Fin 1=>1)
        refine ⟨fun i=>(1/u)*ca i,?_⟩
        rw [AwgnFieldProjection.coordinates_scale]
        funext l
        dsimp only [C]
        rw [Fin.addCases_right]
        have D : coordinates A ca l=z l := by
          dsimp [ca]
          rw [append_last_coordinates,coordinates_negative_real]
          change -coordinates P c l+1*a l=a l-coordinates P c l
          grind
        rw [D]

/-- A fixed orthogonal map sends the common polar of m independent rows
into the last two coordinate directions. -/
theorem independent_rows_normal_is_fixed_plane {m : Nat}
    (A : Fin m→Fin (m+2)→R) (h : CoordinateIndependent A) :
    ∃ F : FixedOrthogonalMap (m+2),∀ v : Fin (m+2)→R,
      (∀ i,dot v (A i)=0)→∀ i,F.run v (Fin.castAdd 2 i)=0 := by
  obtain ⟨B,bn,bo,bs⟩ := orthonormal_rows_in_independent_span A h
  obtain ⟨F,FB⟩ := orthonormal_axes_can_be_canonical B bn bo
  refine ⟨F,fun v hv i=>?_⟩
  have H := F.dot_preserve v (B i)
  rw [FB i,basis_dot] at H
  rw [H]
  obtain ⟨c,C⟩ := bs i
  rw [C,dot_coordinates]
  simp [hv,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]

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
