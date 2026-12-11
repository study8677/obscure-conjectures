import AWGNTwelfthTwoGuardAggregateSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)

private theorem two_rows_cases : ∀ q : Fin 2,q=0 ∨ q=1 := by decide

set_option maxHeartbeats 1000000 in
theorem two_guard_negative_cone_after_orthogonal_spent_ray {d : Nat} (D : Fin 2→Fin d→R)
    (a b : Fin 2) (ab : a≠b) (orth : dot (D a) (D b)=0) (norm : 0<dot (D a) (D a))
    (c : Fin 2→R) (cp : ∀ j,0≤c j) (x : Fin d→R)
    (xe : x=(fun p=> -(coordinates D c p))) (spent : dot (D a) x=0) :
    c a=0 ∧ 0≤c b ∧ x=(fun p=> -(c b*D b p)) := by
  have V u : coordinates D c u=c a*D a u+c b*D b u := by
    change finSum (fun j=>c j*D j u)=_
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    rcases two_rows_cases a with rfl|rfl <;> rcases two_rows_cases b with rfl|rfl
    · exact (ab rfl).elim
    · rfl
    · exact by grind only
    · exact (ab rfl).elim
  have cross : dot x (D a)=0 := (dot_comm _ _).trans spent
  rw [xe,negative_frame_dot_eq_sumSixResidual] at cross
  have dotV : finSum (fun j=>c j*(-dot (D j) (D a))) = c a*(-dot (D a) (D a)) := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    have opp : dot (D b) (D a)=0 := (dot_comm _ _).trans orth
    rcases two_rows_cases a with rfl|rfl <;> rcases two_rows_cases b with rfl|rfl
    · exact (ab rfl).elim
    · change c 0*(-dot (D 0) (D 0))+c 1*(-dot (D 1) (D 0))=_
      rw [opp];grind only
    · change c 0*(-dot (D 0) (D 1))+c 1*(-dot (D 1) (D 1))=_
      rw [opp];grind only
    · exact (ab rfl).elim
  rw [dotV] at cross
  have cz : c a=0 := by
    have neq : -dot (D a) (D a)≠0 := by grind only
    have u := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) neq
    have w := congrArg (fun z:R=>z*(1/(-dot (D a) (D a)))) cross
    grind only
  refine ⟨cz,cp b,?_⟩
  funext u
  rw [congrFun xe u,V,cz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
