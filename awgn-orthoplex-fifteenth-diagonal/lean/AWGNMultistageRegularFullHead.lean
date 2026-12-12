import AWGNManyAtomPhysicalReblend
import AWGNMultistageRegularFrameScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)

theorem reblend_full_head_terminal_zero {n h d : Nat} (dim : d=n+h)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (E : Fin h→Fin d→R) (EI : CoordinateIndependent E) (WI : CoordinateIndependent W0)
    (EW : ∀ i j,dot (W0 i) (E j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (U : Nat→Fin d→R) (ort : ∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) :
    ∃ J : Nat,∀ t,orthogonalResidual (W (t+J)) (hw (t+J)) (U (t+J))=(fun _=>0) := by
  subst d
  obtain ⟨J,Z⟩ := moving_normal_space_probes_exact_zero W W0 E WI EI EW WL
  refine ⟨J,fun t=>funext (fun j=>?_ )⟩
  exact Z _ (by omega) _ (orthogonal_residual_spec _ _ _) (ort _) j

theorem reblend_full_head_finite_zero {n h d : Nat} (dim : d=n+h)
    (W0 : Fin n→Fin d→R) (E : Fin h→Fin d→R) (EI : CoordinateIndependent E) (WI : CoordinateIndependent W0)
    (EW : ∀ i j,dot (W0 i) (E j)=0)
    (x : Fin d→R) (xW : ∀ i,dot (W0 i) x=0) (xE : ∀ i,dot (E i) x=0) :
    ∀ j,x j=0 := by
  subst d
  obtain ⟨J,Z⟩ := moving_normal_space_probes_exact_zero (fun _=>W0) W0 E WI EI EW (fun i j=>limit_const _)
  exact Z J (Nat.le_refl _) x xW xE

theorem regular_terminal_score_target_edges {k d : Nat}
    (U : Nat→Fin d→R) (F : Nat→Fin k→Fin d→R)
    (fl : ∀ i j,RealConverges (fun t=>F t i j) 0)
    (score : ∀ i,RealConverges (fun t=>dot (U t) (F t i)) 0) :
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (F t)) := by
  let X : Nat→Fin (k+1)→Fin d→R := fun t=>Fin.cases (U t) (F t)
  have lim i j (ne : i≠j) : RealConverges (fun t=>dot (X t i) (X t j)) 0 := by
    revert ne
    refine Fin.cases (fun j=>?_) (fun i j=>?_) i j
    · exact Fin.cases (fun ne=>False.elim (ne rfl)) (fun j _=>score j) j
    · refine Fin.cases (fun _=>?_) (fun j _=>?_) j
      · simpa only [X,Fin.cases_succ,Fin.cases_zero,AwgnFieldProjection.dot_comm (F _ i)] using score i
      · have L := limit_dot _ _ _ _ (fl i) (fl j)
        simpa only [X,Fin.cases_succ,AwgnFieldProjection.dot_zero_right] using L
  have ed := target_dot_edges_of_compression X (fun _ (_ : Fin 0)=>0) (fun _=>0) lim
    (fun _ _ _=>by rw [AwgnFieldProjection.dot_zero_right];exact AwgnFieldToolkit.le_refl)
  simpa only [Nat.sub_zero] using ed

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
