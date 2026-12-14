import AWGNAffineCentroid

namespace AwgnCompletion
open AwgnFieldProjection (dot dot_comm dot_sub basisVec finSum finSum_single)
local notation "R" => RatCompletion

noncomputable def blockSimplex {k : Nat} (a : Fin k) : Fin k→R :=
  fun j=>basisVec a j - 1/(k:R)

theorem block_size_pos {k : Nat} (a : Fin k) : 0<(k:R) := by
  change ofRat 0 < ofRat (k:Rat)
  apply (rat_lt_iff 0 (k:Rat)).mpr
  exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt

theorem basis_dot {k : Nat} (v : Fin k→R) (a : Fin k) : dot v (basisVec a)=v a := by
  unfold dot
  have E : (fun j=>v j*basisVec a j) = fun j=>if j=a then v j else 0 := by
    funext j
    by_cases e : j=a
    · simp [basisVec,e] <;> grind
    · simp [basisVec,e,AwgnFieldToolkit.mul_zero]
  rw [E,finSum_single]

theorem simplex_cross {k : Nat} (a b : Fin k) (hab : a≠b) :
    dot (blockSimplex a) (blockSimplex b) = -(1/(k:R)) := by
  let c : R := 1/(k:R)
  have hc : c*(k:R)=1 := AwgnFieldToolkit.div_mul_cancel (by have H:=block_size_pos a;grind)
  have dotc : dot (fun (_ : Fin k)=>c) (fun _=>c)=c := by
    unfold dot
    rw [finSum_const_real]
    grind
  unfold blockSimplex
  change dot (fun j=>basisVec a j-c) (fun j=>basisVec b j-c)= -c
  rw [dot_sub,basis_dot,dot_comm (fun j=>basisVec a j-c),dot_sub,basis_dot,dotc]
  have E : basisVec a b=(0:R) := by simp [basisVec,Ne.symm hab]
  rw [E]
  grind

theorem simplex_sum {k : Nat} (j : Fin k) :
    finSum (fun a=>blockSimplex a j)=0 := by
  have H := block_size_pos j
  have E : (1/(k:R))*(k:R)=1 := AwgnFieldToolkit.div_mul_cancel (by grind)
  unfold blockSimplex
  rw [AwgnFieldProjection.finSum_sub,finSum_const_real]
  have F : (fun a : Fin k=>basisVec a j) = fun a=>if a=j then (1:R) else 0 := by
    funext a
    by_cases e : a=j
    · subst a
      simp [basisVec]
    · simp [basisVec,e,Ne.symm e]
  rw [F,finSum_single]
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
