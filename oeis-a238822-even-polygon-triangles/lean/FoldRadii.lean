import PairSums

namespace A238822Even

def foldLeft (n r : Nat) : Nat := (r-2*n)+(2*n-r)
def foldRight (n r : Nat) : Nat := min (r+2*n) (4*n-r)

theorem folded_count_conditions {n r : Nat} (r0 : 0<r) (r3 : r<3*n)
    (r1 : r≠n) (r2 : r≠2*n) :
    let x := foldLeft n r
    let y := foldRight n r
    Proper n (r,x,y) ∧ PairBounds n (r,x,y) ∧ SameParity (r,x,y) ∧ x≠y := by
  simp only [foldLeft,foldRight,Proper,PairBounds,SameParity,Nat.min_def]
  split <;> omega

theorem folded_boundary {n r : Nat} (r0 : 0<r) (r3 : r<3*n) :
    (¬ Proper n (r,foldLeft n r,foldRight n r)) ↔ r=n ∨ r=2*n := by
  simp only [foldLeft,foldRight,Proper,Nat.min_def]
  split <;> omega

theorem central_fold (k : Nat) :
    foldLeft (2*k) (3*k)=k ∧ foldRight (2*k) (3*k)=5*k := by
  simp only [foldLeft,foldRight,Nat.min_def]
  split <;> omega

end A238822Even

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
