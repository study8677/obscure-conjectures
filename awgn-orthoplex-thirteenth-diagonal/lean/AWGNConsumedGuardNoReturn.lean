import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)
open AwgnFieldToolkit (le_of_lt)

theorem consumed_guard_no_return_from_disjoint_sponsor {d : Nat}
    (U V P Q : Nat→Fin d→R) (K : R) (q u : Nat→R)
    (q0 : ∀ t,0≤q t) (u0 : ∀ t,0≤u t)
    (Ω : R) (qL : RealConverges q Ω) (uL : RealConverges u 0)
    (x D : Fin d→R) (c : R) (cp : 0<c)
    (xp : dot D x≤0)
    (xL : ∀ j,RealConverges (fun t=>q t*P t j) (x j))
    (sL : ∀ j,RealConverges (fun t=>u t*Q t j) (-(c*D j)))
    (rel : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K) :
    dot D x=0 := by
  have h := normalized_relative_pair_score_nonpositive _ P Q q u K Ω 0 x (fun j=> -(c*D j)) rel
    q0 u0 qL uL (by rw [AwgnFieldToolkit.mul_zero]) xL sL
  rw [show (fun j=> -(c*D j))=(fun j=>(-c)*D j) by funext j;grind only, dot_scale_right_real,dot_comm x] at h
  apply Classical.byContradiction
  intro ne
  have xc : 0< -(dot D x) := by grind only
  have s := AwgnFieldToolkit.mul_pos cp xc
  grind only

theorem consumed_guard_no_return_via_exact_probe {d : Nat} (P : Nat→Fin d→R) (q : Nat→R)
    (x D : Fin d→R) (lim : ∀ j,RealConverges (fun t=>q t*P t j) (x j))
    (ort : ∀ t,dot D (P t)=0) : dot D x=0 := by
  have H := limit_dot _ _ _ _ (fun j=>limit_const (D j)) lim
  have E : (fun t=>dot D (fun j=>q t*P t j))=(fun _=>0) := by
    funext t
    rw [dot_scale_right_real,ort,AwgnFieldToolkit.mul_zero]
  rw [E] at H
  exact limit_unique _ _ _ H (limit_const 0)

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
