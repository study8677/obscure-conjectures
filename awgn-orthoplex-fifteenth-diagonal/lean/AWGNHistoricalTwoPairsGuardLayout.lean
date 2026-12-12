import AWGNHistoricalTwoPairFlatSupport

namespace AwgnCompletion

def historicalTwoPairsGuardArity (a : Nat) : Fin 4→Nat :=
  Fin.addCases (m:=3) (n:=1) (Fin.cases a (fun _ : Fin 2=>1)) (fun _ : Fin 1=>0)

theorem historicalTwoPairsGuardSize_left (a : Nat) (k : Fin 3) :
    historicalTwoPairsGuardArity a (Fin.castAdd 1 k)+1=historicalTwoPairSize (a+1) k := by
  simp only [historicalTwoPairsGuardArity,Fin.addCases_left]
  exact Fin.cases (motive:=fun k=>Fin.cases a (fun _ : Fin 2=>1) k+1=historicalTwoPairSize (a+1) k) rfl (fun _=>rfl) k

theorem historicalTwoPairsGuardSize_right (a : Nat) (k : Fin 1) :
    historicalTwoPairsGuardArity a (Fin.natAdd 3 k)+1=1 := by
  simp only [historicalTwoPairsGuardArity,Fin.addCases_right,Nat.zero_add]

def historicalTwoPairsGuardIndex (a : Nat) : (k : Fin 4)→Fin (historicalTwoPairsGuardArity a k+1)→Fin (((a+1)+2+2)+1) :=
  Fin.addCases (m:=3) (n:=1) (motive:=fun k=>Fin (historicalTwoPairsGuardArity a k+1)→Fin (((a+1)+2+2)+1))
    (fun k j=>Fin.castAdd 1 (historicalTwoPairIndex (a+1) k (Fin.cast (historicalTwoPairsGuardSize_left a k) j)))
    (fun k j=>Fin.natAdd ((a+1)+2+2) (Fin.cast (historicalTwoPairsGuardSize_right a k) j))

def historicalTwoPairsGuardGroup (a : Nat) : Fin (((a+1)+2+2)+1)→Fin 4 :=
  Fin.addCases (fun j=>Fin.castAdd 1 (historicalTwoPairBlock (a+1) j)) (fun _ : Fin 1=>3)

theorem historicalTwoPairsGuardGroup_index (a : Nat) (k : Fin 4) (j : Fin (historicalTwoPairsGuardArity a k+1)) :
    historicalTwoPairsGuardGroup a (historicalTwoPairsGuardIndex a k j)=k := by
  revert j
  refine Fin.addCases (m:=3) (n:=1) (motive:=fun k=>∀ (j : Fin (historicalTwoPairsGuardArity a k+1)),
    historicalTwoPairsGuardGroup a (historicalTwoPairsGuardIndex a k j)=k) ?_ ?_ k
  · intro k j
    simp only [historicalTwoPairsGuardIndex,historicalTwoPairsGuardGroup,Fin.addCases_left,historicalTwoPairBlock_index]
  · intro k j
    simp only [historicalTwoPairsGuardIndex,historicalTwoPairsGuardGroup,Fin.addCases_right]
    exact Fin.ext (by have h:=k.isLt;change 3=3+k.val;omega)

theorem historicalTwoPairsGuardIndex_inj (a : Nat) (k : Fin 4) : Function.Injective (historicalTwoPairsGuardIndex a k) := by
  refine Fin.addCases (m:=3) (n:=1) (motive:=fun k=>Function.Injective (historicalTwoPairsGuardIndex a k)) ?_ ?_ k
  · intro k i j h
    simp only [historicalTwoPairsGuardIndex,Fin.addCases_left] at h
    have hh : historicalTwoPairIndex (a+1) k (Fin.cast (historicalTwoPairsGuardSize_left a k) i)=historicalTwoPairIndex (a+1) k (Fin.cast (historicalTwoPairsGuardSize_left a k) j) := Fin.ext (congrArg (fun u : Fin (((a+1)+2+2)+1)=>u.val) h)
    have z := historicalTwoPairIndex_inj (a+1) k hh
    exact Fin.ext (congrArg (fun u : Fin (historicalTwoPairSize (a+1) k)=>u.val) z)
  · intro k i j h
    simp only [historicalTwoPairsGuardIndex,Fin.addCases_right] at h
    have z := congrArg (fun u : Fin (((a+1)+2+2)+1)=>u.val) h
    exact Fin.ext (by change (a+1)+2+2+i.val=(a+1)+2+2+j.val at z;omega)

theorem historicalTwoPairsGuardIndex_cover (a : Nat) (i : Fin (((a+1)+2+2)+1)) :
    ∃ k j,historicalTwoPairsGuardIndex a k j=i := by
  refine Fin.addCases (motive:=fun i=>∃ k j,historicalTwoPairsGuardIndex a k j=i) ?_ ?_ i
  · intro i
    obtain ⟨k,j,e⟩ := historicalTwoPairIndex_cover (a+1) i
    let eq := historicalTwoPairsGuardSize_left a k
    refine ⟨Fin.castAdd 1 k,Fin.cast eq.symm j,?_⟩
    simp only [historicalTwoPairsGuardIndex,Fin.addCases_left]
    rw [show Fin.cast eq (Fin.cast eq.symm j)=j from Fin.ext rfl,e]
  · intro i
    refine ⟨Fin.natAdd 3 (0:Fin 1),Fin.cast (historicalTwoPairsGuardSize_right a 0).symm i,?_⟩
    simp only [historicalTwoPairsGuardIndex,Fin.addCases_right]
    exact Fin.ext rfl

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
