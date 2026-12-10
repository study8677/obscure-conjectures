import AWGNCentroidInputBound

namespace AwgnCompletion
open AwgnFieldProjection (finSum dot dot_sub dot_coordinates coordinates)
local notation "R" => RatCompletion

/-- Sharp block-specific slack. No global centroid size is substituted. -/
theorem centroid_difference_only_pair_slack {m d : Nat} (Y : Fin m→Fin d→R)
    (w : Fin m→R) (x : Fin d→R) (U c : R)
    (hw : finSum w=1) (hc : 0<c)
    (h : ∀ j,c≤w j ∧ dot x (Y j)≤U) (i j : Fin m) :
    -((U-dot x (coordinates Y w))/c)≤dot x (fun a=>Y i a-Y j a) ∧
      dot x (fun a=>Y i a-Y j a)≤(U-dot x (coordinates Y w))/c := by
  have E : finSum (fun j=>w j*dot x (Y j))=dot x (coordinates Y w) :=
    (dot_coordinates _ _ _).symm
  obtain ⟨l,r⟩ := weighted_difference_bounds w (fun j=>dot x (Y j)) U c hw
    (AwgnFieldToolkit.le_of_lt hc) h i j
  rw [E] at l r
  let L := U-dot x (coordinates Y w)
  have hd : (L/c)*c=L := AwgnFieldToolkit.div_mul_cancel (by grind)
  change -L≤c*(dot x (Y i)-dot x (Y j)) at l
  change c*(dot x (Y i)-dot x (Y j))≤L at r
  rw [dot_sub]
  constructor
  · change -(L/c)≤dot x (Y i)-dot x (Y j)
    by_cases N : -(L/c)≤dot x (Y i)-dot x (Y j)
    · exact N
    · have T := AwgnFieldToolkit.mul_pos hc
        (show 0< -(L/c) - (dot x (Y i)-dot x (Y j)) by grind)
      grind
  · change dot x (Y i)-dot x (Y j)≤L/c
    by_cases N : dot x (Y i)-dot x (Y j)≤L/c
    · exact N
    · have T := AwgnFieldToolkit.mul_pos hc
        (show 0< (dot x (Y i)-dot x (Y j)) - L/c by grind)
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
