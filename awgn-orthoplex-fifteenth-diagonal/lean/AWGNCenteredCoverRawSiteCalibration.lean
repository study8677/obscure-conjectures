import AWGNTriangleRegularHistoricalRooms
import AWGNPhysicalCenteredSimplexPacketFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnFieldToolkit (le_of_lt div_mul_cancel mul_pos)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 2500000 in
theorem centered_cover_site_calibration_on_subsequence {a k d : Nat}
    (s u : Nat→R) (up : ∀ t,0<u t) (u0 : RealConverges u 0) (sp : ∀ t,0<s t)
    (β I : Nat→Fin a→R) (bp : ∀ t i,0<β t i) (bm : ∀ t,finSum (β t)=1)
    (Ip : ∀ t i,0<I t i)
    (fine : ∀ i,RealConverges (fun t=>I t i/(u t*β t i)) 0)
    (room : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (RB : Nat→Fin a→Fin d→R) (F : Fin k→Fin d→R) (pick : Fin k→Fin a)
    (FL : ∀ i j,RealConverges (fun t=>I t (pick i)*RB t (pick i) j) (F i j)) (seed : Fin a) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ g : Nat→R, (∀ t,0<g t) ∧
      RealConverges (fun t=>g t/u (σ t)) 0 ∧
      (∀ i,RealConverges (fun t=>s (σ t)/(g t*β (σ t) i)) 0) ∧
      ∃ cal : Nat→Fin k→Fin a→R,
        (∀ i j,RealConverges (fun t=>coordinates (RB (σ t)) (cal t i) j) (F i j)) ∧
        (∀ i j,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (cal t i j/(g t*β (σ t) j))≤M) := by
  classical
  obtain ⟨σ,ss,g,gp,gu,_,sr,rr⟩ := diagonal_two_historical_rooms u s up u0
    (fun t=>le_of_lt (sp t)) β I bp bm (fun t i=>le_of_lt (Ip t i)) room fine seed
  let cal := fun t i j=>if j=pick i then I (σ t) j else 0
  refine ⟨σ,ss,g,gp,gu,sr,cal,?_,?_⟩
  · intro i j
    have eq t : coordinates (RB (σ t)) (cal t i) j=I (σ t) (pick i)*RB (σ t) (pick i) j := by
      unfold coordinates
      let f (a : Fin a) := I (σ t) a*RB (σ t) a j
      have e : (fun a=>cal t i a*RB (σ t) a j)=(fun a=>if a=pick i then f a else 0) := by
        funext a
        by_cases h : a=pick i
        · simp only [cal,h,ite_true,f]
        · simp only [cal,h,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_single]
    simpa only [eq] using limit_along_strict_steps _ _ (FL i j) σ ss
  · intro i j
    by_cases h : j=pick i
    · obtain ⟨N,H⟩ := rr j 1 (by grind only)
      exact ⟨1,by grind only,N,fun t ht=>by
        have e := H t ht
        simp only [cal,h,ite_true]
        unfold realAbs
        split <;> have e₁ := e.1 <;> have e₂ := e.2 <;> grind only⟩
    · refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
      have e := div_mul_cancel (a:=(0:R)) (show g t*β (σ t) j≠0 from by
        have p := mul_pos (gp t) (bp (σ t) j)
        grind only)
      have z : (0:R)/(g t*β (σ t) j)=0 := by grind only
      simp only [cal,h,ite_false,z]
      unfold realAbs
      split <;> grind only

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
