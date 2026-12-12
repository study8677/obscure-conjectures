import AWGNDiagonalHistoricalScale
import AWGNNestedRoomFiniteMass
import AWGNFiniteSubsequenceSynchronization

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg)
open AwgnBisection (StrictSteps)

theorem diagonal_two_historical_rooms {a : Nat}
    (q s : Nat→R) (qp : ∀ t,0<q t) (qL : RealConverges q 0) (s0 : ∀ t,0≤s t)
    (α z : Nat→Fin a→R) (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1) (z0 : ∀ t i,0≤z t i)
    (SL : ∀ i,RealConverges (fun t=>s t/(q t*α t i)) 0)
    (ZL : ∀ i,RealConverges (fun t=>z t i/(q t*α t i)) 0)
    (ix : Fin a) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ g : Nat→R,(∀ t,0<g t) ∧
      RealConverges (fun t=>g t/q (σ t)) 0 ∧
      RealConverges (fun t=>s (σ t)/g t) 0 ∧
      (∀ i,RealConverges (fun t=>s (σ t)/(g t*α (σ t) i)) 0) ∧
      ∀ i,RealConverges (fun t=>z (σ t) i/(g t*α (σ t) i)) 0 := by
  let β : Nat→Fin (a+a)→R := fun t=>Fin.addCases (α t) (α t)
  let F : Nat→Fin (a+a)→R := fun t=>Fin.addCases (fun _ : Fin a=>s t) (z t)
  have bp t i : 0<β t i := by
    refine Fin.addCases (motive:=fun i=>0<β t i) ?_ ?_ i
    · intro j;simpa only [β,Fin.addCases_left] using ap t j
    · intro j;simpa only [β,Fin.addCases_right] using ap t j
  have F0 t i : 0≤F t i := by
    refine Fin.addCases (motive:=fun i=>0≤F t i) ?_ ?_ i
    · intro j;simpa only [F,Fin.addCases_left] using s0 t
    · intro j;simpa only [F,Fin.addCases_right] using z0 t j
  have FL i : RealConverges (fun t=>F t i/(q t*β t i)) 0 := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>F t i/(q t*β t i)) 0) ?_ ?_ i
    · intro j;simpa only [F,β,Fin.addCases_left] using SL j
    · intro j;simpa only [F,β,Fin.addCases_right] using ZL j
  obtain ⟨σ,ss,g,gp,gap,rooms⟩ := diagonal_historical_scale q qp qL β F bp F0 FL
  have S i : RealConverges (fun t=>s (σ t)/(g t*α (σ t) i)) 0 := by
    simpa only [F,β,Fin.addCases_left] using rooms (Fin.castAdd a i)
  have V i : RealConverges (fun t=>z (σ t) i/(g t*α (σ t) i)) 0 := by
    simpa only [F,β,Fin.addCases_right] using rooms (Fin.natAdd a i)
  refine ⟨σ,ss,g,gp,gap,?_,S,V⟩
  apply nested_room_from_pointwise_comparison (fun t=>s (σ t)) (fun t=>g t*α (σ t) ix) g 1
    (fun t=>s0 _) (fun t=>mul_pos (gp t) (ap _ _)) gp (by grind only) ?_ (S ix)
  intro t
  have A := nonnegative_finSum_term_le (α (σ t)) (fun i=>le_of_lt (ap _ i)) ix
  rw [am] at A
  have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_left A (le_of_lt (gp t))
  grind only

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
