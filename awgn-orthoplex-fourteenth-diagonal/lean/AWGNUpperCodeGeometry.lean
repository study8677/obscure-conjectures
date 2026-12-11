import AWGNStereographicUpper
import AWGNExponentialUpperBounds

namespace AwgnCompletion
open AwgnFieldProjection (dot dot_comm dot_add_right finSum finSum_partition basisVec)
local notation "R" => RatCompletion

noncomputable def extraMask (k g : Nat) : Fin (k+g)→R :=
  Fin.addCases (fun _ : Fin k=>0) (fun _ : Fin g=>1)

noncomputable def binaryAxis {k : Nat} (g : Nat) : Fin (k+k)→Fin (k+g)→R :=
  Fin.addCases (fun i=>basisVec (Fin.castAdd g i)) (fun i j=> -basisVec (Fin.castAdd g i) j)

def binaryAxisLabel {k : Nat} : Fin (k+k)→Fin k :=
  Fin.addCases id id

noncomputable def singletonAxis {k g : Nat} (i : Fin g) : Fin (k+g)→R :=
  basisVec (Fin.natAdd k i)

noncomputable def commonShift {k g : Nat} (a : R) : Fin (k+g)→R :=
  fun i => -a*extraMask k g i

noncomputable def singletonShift {k g : Nat} (a : R) (i : Fin g) : Fin (k+g)→R :=
  fun j=>commonShift a j+a*singletonAxis i j

noncomputable def squareFreeUpperCode (k g : Nat) (a : R) :
    Fin ((k+k)+g)→Fin (k+g)→R :=
  Fin.addCases (fun i=>stereoUnit (binaryAxis g i) (commonShift a))
    (fun i=>stereoUnit (singletonAxis i) (singletonShift a i))

theorem basis_dot_eq_iff {d : Nat} (i j : Fin d) :
    dot (basisVec i) (basisVec j)=(if j=i then (1:R) else 0) := by
  rw [basis_dot]
  rfl

theorem extra_mask_square (k g : Nat) : dot (extraMask k g) (extraMask k g)=(g:R) := by
  unfold dot extraMask
  rw [finSum_partition]
  simp only [Fin.addCases_left,Fin.addCases_right,AwgnFieldToolkit.zero_mul,
    AwgnFieldProjection.finSum_zero]
  rw [finSum_const_real]
  grind

theorem first_basis_mask_dot {k g : Nat} (i : Fin k) :
    dot (basisVec (Fin.castAdd g i)) (extraMask k g)=0 := by
  rw [dot_comm,basis_dot]
  unfold extraMask
  rw [Fin.addCases_left]

theorem singleton_mask_dot {k g : Nat} (i : Fin g) :
    dot (singletonAxis (k:=k) i) (extraMask k g)=1 := by
  rw [dot_comm]
  unfold singletonAxis
  rw [basis_dot]
  unfold extraMask
  rw [Fin.addCases_right]

theorem binary_axis_dot {k g : Nat} (i j : Fin (k+k)) :
    dot (binaryAxis g i) (binaryAxis g j)=
      if binaryAxisLabel i=binaryAxisLabel j then if i=j then (1:R) else -1 else 0 := by
  classical
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · refine Fin.addCases (fun b=>?_) (fun b=>?_) j
    · simp only [binaryAxis,binaryAxisLabel,Fin.addCases_left,basis_dot_eq_iff,id_eq]
      by_cases h : a=b
      · subst b
        simp
      · have N1 : Fin.castAdd g b≠Fin.castAdd g a := by
          intro T
          have G := congrArg Fin.val T
          simp only [Fin.val_castAdd] at G
          exact h (Fin.ext G.symm)
        simp only [h,N1,ite_false] <;> grind
    · simp only [binaryAxis,binaryAxisLabel,Fin.addCases_left,Fin.addCases_right,id_eq]
      have N : Fin.castAdd k a≠Fin.natAdd k b := by
        intro E
        have H := congrArg Fin.val E
        simp only [Fin.val_castAdd,Fin.val_natAdd] at H
        omega
      have E : (fun j=> -basisVec (Fin.castAdd g b) j) =
          (fun j=>(-1:R)*basisVec (Fin.castAdd g b) j) := by funext i;grind
      rw [E,dot_scale_right_real,basis_dot_eq_iff]
      by_cases h : a=b
      · subst b
        simp <;> grind
      · have N1 : Fin.castAdd g b≠Fin.castAdd g a := by
          intro T
          have G := congrArg Fin.val T
          simp only [Fin.val_castAdd] at G
          exact h (Fin.ext G.symm)
        simp only [h,N1,ite_false] <;> grind
  · refine Fin.addCases (fun b=>?_) (fun b=>?_) j
    · simp only [binaryAxis,binaryAxisLabel,Fin.addCases_left,Fin.addCases_right,id_eq]
      have N : Fin.natAdd k a≠Fin.castAdd k b := by
        intro E
        have H := congrArg Fin.val E
        simp only [Fin.val_castAdd,Fin.val_natAdd] at H
        omega
      have E : (fun j=> -basisVec (Fin.castAdd g a) j) =
          (fun j=>(-1:R)*basisVec (Fin.castAdd g a) j) := by funext i;grind
      rw [E,dot_scale_left_real,basis_dot_eq_iff]
      by_cases h : a=b
      · subst b
        simp <;> grind
      · have N1 : Fin.castAdd g b≠Fin.castAdd g a := by
          intro T
          have G := congrArg Fin.val T
          simp only [Fin.val_castAdd] at G
          exact h (Fin.ext G.symm)
        simp only [h,N1,ite_false] <;> grind
    · simp only [binaryAxis,binaryAxisLabel,Fin.addCases_right,id_eq]
      have E (c : Fin k) : (fun j=> -basisVec (Fin.castAdd g c) j) =
          (fun j=>(-1:R)*basisVec (Fin.castAdd g c) j) := by funext i;grind
      rw [E a,E b,dot_scale_left_real,dot_scale_right_real,basis_dot_eq_iff]
      by_cases h : a=b
      · subst b
        simp <;> grind
      · have N1 : Fin.castAdd g b≠Fin.castAdd g a := by
          intro T
          have G := congrArg Fin.val T
          simp only [Fin.val_castAdd] at G
          exact h (Fin.ext G.symm)
        simp only [h,N1,ite_false] <;> grind

theorem binary_mask_and_extra {k g : Nat} (i : Fin (k+k)) :
    dot (binaryAxis g i) (extraMask k g)=0 ∧ ∀ j : Fin g,dot (binaryAxis g i) (singletonAxis j)=0 := by
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · simp only [binaryAxis,Fin.addCases_left]
    refine ⟨first_basis_mask_dot a,fun j=>?_⟩
    unfold singletonAxis
    rw [basis_dot_eq_iff]
    have N : Fin.natAdd k j≠Fin.castAdd g a := by
      intro e
      have H := congrArg Fin.val e
      simp only [Fin.val_castAdd,Fin.val_natAdd] at H
      omega
    simp [N]
  · simp only [binaryAxis,Fin.addCases_right]
    have E : (fun j=> -basisVec (Fin.castAdd g a) j) =
        (fun j=>(-1:R)*basisVec (Fin.castAdd g a) j) := by funext i;grind
    rw [E,dot_scale_left_real,first_basis_mask_dot]
    refine ⟨by grind,fun j=>?_⟩
    unfold singletonAxis
    rw [dot_scale_left_real,basis_dot_eq_iff]
    have N : Fin.natAdd k j≠Fin.castAdd g a := by
      intro e
      have H := congrArg Fin.val e
      simp only [Fin.val_castAdd,Fin.val_natAdd] at H
      omega
    simp [N,AwgnFieldToolkit.mul_zero]

theorem singleton_axis_dot {k g : Nat} (i j : Fin g) :
    dot (singletonAxis (k:=k) i) (singletonAxis j)=(if j=i then (1:R) else 0) := by
  unfold singletonAxis
  rw [basis_dot_eq_iff]
  by_cases h : i=j
  · subst j
    simp
  · have N : Fin.natAdd k j≠Fin.natAdd k i := by
      intro E
      have Q := congrArg Fin.val E
      simp only [Fin.val_natAdd] at Q
      exact h (Fin.ext (by omega))
    simp only [N,Ne.symm h,ite_false]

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
