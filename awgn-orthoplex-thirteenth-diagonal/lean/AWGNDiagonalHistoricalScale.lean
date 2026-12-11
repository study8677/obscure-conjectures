import AWGNSimplexNormalizedProbeRows
import AWGNNestedGaugeRatioRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt le_refl mul_pos div_mul_cancel)

private theorem finite_room_threshold {a : Nat}
    (f : Fin a→Nat→R) (L : ∀ i,RealConverges (f i) 0) (ε : R) (ep : 0<ε) :
    ∃ N, ∀ t,N≤t→∀ i, f i t<ε := by
  induction a with
  | zero => exact ⟨0,fun _ _ i=>Fin.elim0 i⟩
  | succ a ih =>
    obtain ⟨N,H⟩ := L 0 ε ep
    obtain ⟨M,U⟩ := ih (fun i=>f i.succ) (fun i=>L i.succ)
    refine ⟨max N M,fun t ht i=>?_⟩
    refine Fin.cases (motive:=fun i=> f i t<ε) ?_ ?_ i
    · have U := (H t (Nat.le_trans (Nat.le_max_left N M) ht)).1
      grind only
    · exact fun j=>U t (Nat.le_trans (Nat.le_max_right N M) ht) j

set_option maxHeartbeats 2600000 in
/-- On a common strict extraction, finite nonnegative normalized rooms may all be
maintained at an intermediate scale that is strictly smaller than the current
compact scale. The auxiliary vanishing profile is taken on the subsequence index,
not on the extracted times. -/
theorem diagonal_historical_scale {a : Nat}
    (q : Nat→R) (qp : ∀ t,0<q t) (qL : RealConverges q 0)
    (α f : Nat→Fin a→R) (ap : ∀ t i,0<α t i) (f0 : ∀ t i,0≤f t i)
    (L : ∀ i,RealConverges (fun t=>f t i/(q t*α t i)) 0) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ g : Nat→R,(∀ t,0<g t) ∧
      RealConverges (fun t=>g t/q (σ t)) 0 ∧
      ∀ i,RealConverges (fun t=>f (σ t) i/(g t*α (σ t) i)) 0 := by
  classical
  have T t := finite_room_threshold _ L (q t*q t) (mul_pos (qp t) (qp t))
  let N := fun t=>Classical.choose (T t)
  have H t u (hu : N t≤u) := Classical.choose_spec (T t) u hu
  let σ : Nat→Nat := fun t=>Nat.rec (motive:=fun _=>Nat) (N 0) (fun j prev=>max (prev+1) (N (j+1))) t
  have hs : StrictSteps σ := by
    intro t
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hn t : N t≤σ t := by
    cases t with
    | zero => exact Nat.le_refl _
    | succ t => exact Nat.le_max_right _ _
  let g := fun t=>q (σ t)*q t
  have gp t : 0<g t := mul_pos (qp _) (qp _)
  refine ⟨σ,hs,g,gp,?_,?_⟩
  · have E t : g t/q (σ t)=q t := by
      have qn : q (σ t)≠0 := by have P:=qp (σ t);grind only
      have A := div_mul_cancel (a:=g t) qn
      have B := div_mul_cancel (a:=(1:R)) qn
      have G : g t=q (σ t)*q t := rfl
      have E := congrArg (fun x:R=>x*(1/q (σ t))) (show (g t/q (σ t))*q (σ t)=q t*q (σ t) by grind only)
      grind only
    simpa only [E] using qL
  · intro i
    apply scaled_bound_limit_zero _ q qL (fun t=>frame_div_nonnegative _ _ (f0 _ _) (mul_pos (gp t) (ap _ _)))
    intro t
    have denP := mul_pos (qp (σ t)) (ap (σ t) i)
    have denG := mul_pos (gp t) (ap (σ t) i)
    have d : g t*α (σ t) i=(q (σ t)*α (σ t) i)*q t := by dsimp only [g];grind only
    have A := div_mul_cancel (a:=f (σ t) i) (show q (σ t)*α (σ t) i≠0 by grind only)
    have B := div_mul_cancel (a:=f (σ t) i) (show g t*α (σ t) i≠0 by grind only)
    have C := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (le_of_lt (H t (σ t) (hn t) i)) (le_of_lt denP)
    apply positive_scale_le_cancel denG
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
