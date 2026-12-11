import AWGNSaturatedGuardCircuitCapacity
import AWGNIndexedSimplexWeights
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

set_option maxHeartbeats 13000000 in
theorem normalize_single_foreign_guard_circuit {a b u d : Nat}
    (V : Fin u→Fin d→R) (tag : Fin b→Fin u) (I : Fin (a+1)→Fin u) (Ii : Function.Injective I)
    (c : Fin (a+1)→R) (cp : ∀ j,0<c j)
    (cz : coordinates (fun i=>V (I i)) c=(fun _=>0))
    (bas : ∀ j,CoordinateIndependent (fun k=>V (I (omitFamilyIndex j k))))
    (i : Fin (a+1)) (others : ∀ j,j≠i→∃ g,I j=tag g) :
    ∃ (D : Fin a→Fin b) (r : Fin a→R),
      Function.Injective D ∧ (∀ j,0<r j) ∧
      (∀ j,I (finExcept i j)=tag (D j)) ∧
      V (I i)=(fun j=> -(coordinates (fun g=>V (tag (D g))) r j)) := by
  let p : Fin (a+1)→Fin (a+1) := Fin.cases i (finExcept i)
  have pi : Function.Injective p := by
    intro m n
    refine Fin.cases (motive:=fun m=>∀ n,p m=p n→m=n) ?_ ?_ m n
    · intro n
      exact Fin.cases (motive:=fun n=>p 0=p n→0=n)
        (fun _=>rfl) (fun n eq=>(finExcept_avoids i n eq.symm).elim) n
    · intro m n
      exact Fin.cases (motive:=fun n=>p m.succ=p n→m.succ=n)
        (fun eq=>(finExcept_avoids i m eq).elim) (fun n eq=>congrArg Fin.succ (finExcept_injective i eq)) n
  obtain ⟨u',up,uz,_⟩ := positive_circuit_reindex (fun j=>V (I j)) c cp cz bas p pi
  have hit j := others (finExcept i j) (finExcept_avoids i j)
  let D j := Classical.choose (hit j)
  have de j : I (finExcept i j)=tag (D j) := Classical.choose_spec (hit j)
  have di : Function.Injective D := fun a b e=>finExcept_injective i
    (Ii ((de a).trans ((congrArg tag e).trans (de b).symm)))
  let r (j : Fin a) := u' j.succ/u' 0
  have rp j : 0<r j := (dual_positive_quantities_nonzero _ _ (up j.succ) (up 0)).2.2.2
  refine ⟨D,r,di,rp,de,funext (fun j=>?_ )⟩
  have h := congrFun uz j
  change finSum (fun q=>u' q*V (I (p q)) j)=0 at h
  rw [AwgnFieldProjection.finSum_succ] at h
  change u' 0*V (I i) j+finSum (fun q : Fin a=>u' q.succ*V (I (finExcept i q)) j)=0 at h
  simp only [de] at h
  have nr : u' 0≠0 := by have pos:=up 0;grind only
  have id := div_mul_cancel (a:=(1:R)) nr
  have rscale : r=(fun t=>(1/u' 0)*u' t.succ) := funext (fun u=>by dsimp [r];grind only)
  rw [rscale,AwgnFieldProjection.coordinates_scale]
  have q := congrArg (fun x:R=>x*(1/u' 0)) h
  change V (I i) j= -((1/u' 0)*finSum (fun t=>u' t.succ*V (tag (D t)) j))
  grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
