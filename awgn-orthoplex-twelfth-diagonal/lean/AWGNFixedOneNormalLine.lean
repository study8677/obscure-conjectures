import AWGNFixedNormalCompressionGeneral
import AWGNCommonLineCoordinates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)

theorem fixed_joined_references_force_common_line {n h d : Nat} {a : Type}
    (dim : d=(n+h)+1) (W : Fin n→Fin d→R) (E : Fin h→Fin d→R)
    (WI : CoordinateIndependent W) (EI : CoordinateIndependent E)
    (WE : ∀ i j,dot (W i) (E j)=0) (F : a→Fin d→R)
    (FW : ∀ i j,dot (W j) (F i)=0) (FE : ∀ i j,dot (E j) (F i)=0)
    (e : Fin d→R) (ep : 0<dot e e) :
    ∃ x : Fin d→R,∃ u : a→R,0<dot x x ∧ ∀ i j,F i j=u i*x j := by
  subst d
  let head := joinVectors W E
  have HI : CoordinateIndependent head :=
    AwgnFieldProjection.independent_orthogonal_join W E WI EI WE
  have Fn i j : dot (head j) (F i)=0 := Fin.addCases (motive:=fun j=>dot (head j) (F i)=0)
    (fun a=>by simpa only [head,joinVectors,Fin.addCases_left] using FW i a)
    (fun b=>by simpa only [head,joinVectors,Fin.addCases_right] using FE i b) j
  obtain ⟨Q,D,_⟩ := fixed_normal_subspace_dot_compression (d:=1) head HI
  have G i j : dot (F i) (F j)=Q (F i) 0*Q (F j) 0 := by
    rw [←D (F i) (F j) (Fn i)]
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  exact rank_one_gram_common_vectors F (fun i=>Q (F i) 0) G e ep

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
