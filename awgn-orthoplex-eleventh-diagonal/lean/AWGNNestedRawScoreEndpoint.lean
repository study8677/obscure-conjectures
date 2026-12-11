import AWGNMaskedVirtualOwnerReceiver
import AWGNTwoMacroLineRoutes
import AWGNRelativeScoreFinitePrefix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

noncomputable def mixedOwnerRadius {n a : Nat} (o : Fin n→Option (Fin a)) (s : Nat→R)
    (θ : Nat→Fin a→R) (t : Nat) (i : Fin n) : R :=
  match o i with | some j=>θ t j/s t | none=>1

set_option maxHeartbeats 2400000 in
/-- A mixed-scale entry calculation can feed the row solve without pretending
that all pairs of owners obey one separable gauge. -/
theorem nested_entry_limits_exact_residual_raw_score {n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (F : Nat→Fin d→R)
    (o : Fin n→Option (Fin a)) (s : Nat→R) (θ : Nat→Fin a→R)
    (K C B : R) (K0 : 0≤K) (C0 : 0≤C) (B0 : 0≤B)
    (sp : ∀ t,0<s t) (θp : ∀ t j,0<θ t j) (mass : ∀ t,finSum (θ t)=1)
    (cap : ∀ t j,dot (Z t j) (F t)≤K)
    (ext : ∀ t i j,o i=some j→realAbs (dot (W t i) (F t))≤C*s t*(K-dot (Z t j) (F t)))
    (free : ∀ t i,o i=none→realAbs (dot (W t i) (F t))≤B)
    (gram : ∀ i j,RealConverges (fun t=>realAbs (axisDefect (W t) i j)*
      mixedOwnerRadius o s θ t j/mixedOwnerRadius o s θ t i) 0)
    (src : ∀ j i,RealConverges (fun t=>realAbs (dot (W t i) (Z t j))*
      θ t j/mixedOwnerRadius o s θ t i) 0)
    (zero : ∀ t j,orthogonalResidual (W t) (hw t) (coordinates (Z t) (θ t)) j=0) :
    RealConverges (fun t=>dot (coordinates (Z t) (θ t)) (F t)) 0 := by
  let U := fun t=>coordinates (Z t) (θ t)
  have load t := masked_virtual_owner_row_load (W t) (Z t) (F t) o (fun _=>true)
    (θ t) (s t) K C B (sp t) (θp t) K0 C0 B0
    (by simp only [ite_true];exact mass t)
    (fun j _=>cap t j) (fun i j e _=>ext t i j e) (fun _ _ _ h=>by cases h) (free t)
  have N0 := nat_real_nonnegative n
  obtain ⟨J,rel⟩ := scaled_row_relative_score_tail W hw U F (mixedOwnerRadius o s θ)
    K ((n:R)*C) ((n:R)*B)
    (fun t=>(load t).1) (mul_nonneg N0 C0) (mul_nonneg N0 B0) gram
    (weighted_raw_forcing_from_entry_limits W Z θ _ (fun t i=>le_of_lt (θp t i))
      (fun t=>(load t).1) src)
    (fun t=>(load t).2.1) (fun t=>(load t).2.2)
  have P : (fun t=>dot (orthogonalResidual (W (t+J)) (hw (t+J)) (U (t+J)))
          (orthogonalResidual (W (t+J)) (hw (t+J)) (F (t+J)))) = (fun _=>0) := by
    funext t
    have Eq : orthogonalResidual (W (t+J)) (hw (t+J)) (U (t+J))=(fun _=>0) :=
      funext (zero (t+J))
    rw [Eq,AwgnFieldProjection.dot_comm,AwgnFieldProjection.dot_zero_right]
  rw [P] at rel
  have L := relative_score_tail_limit rel (limit_const (0:R))
  intro ε ep
  obtain ⟨N,H⟩ := L ε ep
  refine ⟨N+J,fun t ht=>?_ ⟩
  have eq : t-J+J=t := by omega
  simpa only [eq] using H (t-J) (by omega)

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
