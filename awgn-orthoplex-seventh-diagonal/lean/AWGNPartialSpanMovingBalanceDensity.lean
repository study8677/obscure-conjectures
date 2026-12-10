import AWGNPartialSpanMovingBalance
import AWGNFullSpanHeavyBalanceDensity

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent dot_coordinates)

/-- Balance a heavy simplex against a moving family of reference directions,
without cancelling the aggregate outside their span. The owner-profile
budget is preserved. -/
theorem partial_span_moving_balance_with_density {d q : Nat}
    (Y : Nat→Fin (q+1)→Fin d→R) (E : Nat→Fin q→Fin d→R)
    (w N : Nat→Fin (q+1)→R) (s : Nat→R) (C : R)
    (w0 : ∀ t i,0<w t i) (n0 : ∀ t i,0≤N t i) (s0 : ∀ t,0≤s t) (C0 : 0≤C)
    (u : Fin (q+1)→Fin d→R) (e : Fin q→Fin d→R)
    (ul : ∀ i j,RealConverges (fun t=>w t i*Y t i j) (u i j))
    (el : ∀ j r,RealConverges (fun t=>E t j r) (e j r))
    (l : Fin (q+1)→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lc : coordinates u l=fun _=>0)
    (hi : CoordinateIndependent (fun i=>Fin.cases (1:R) (fun j=>dot (e j) (u i))))
    (nv : Fin (q+1)→R) (np : ∀ i,0<nv i)
    (nL : ∀ i,RealConverges (fun t=>w t i*N t i) (nv i))
    (ns : ∀ i,RealConverges (fun t=>s t*N t i) 0) :
    ∃ J U : Nat,∃ α : Nat→Fin (q+1)→R,∃ LA : Nat→R,
      let τ := fun t : Nat=>(t+J)+U
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,N (τ t) i≤LA t*α t i) ∧
      (∀ t j,dot (E (τ t) j) (coordinates (Y (τ t)) (α t))=0) ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (τ t) i))*s (τ t)*s (τ t)*LA t) 0 ∧
      ∃ lam : Nat→Fin (q+1)→R, (∀ t i,0<lam t i) ∧
        (∀ i,RealConverges (fun t=>lam t i) (l i)) ∧
        let den := fun t=>finSum (fun i=>lam t i*w (τ t) i)
        (∀ t,0<den t) ∧ (∀ t i,α t i=lam t i*w (τ t) i/den t) := by
  let Z := fun t i j=>dot (E t j) (Y t i)
  let v := fun i j=>dot (e j) (u i)
  have vl i j : RealConverges (fun t=>w t i*Z t i j) (v i j) := by
    have H := limit_dot _ _ _ _ (el j) (ul i)
    have E : (fun t=>dot (E t j) (fun r=>w t i*Y t i r))=(fun t=>w t i*Z t i j) := by
      funext t
      rw [dot_scale_right_real]
    rwa [E] at H
  have vc : coordinates v l=fun _=>0 := by
    funext j
    change finSum (fun i=>l i*dot (e j) (u i))=0
    rw [←dot_coordinates,lc,AwgnFieldProjection.dot_zero_right]
  obtain ⟨U,lam,lim,lam0,lam1,lamZ⟩ := stable_positive_barycentric_weights
    (fun t i j=>w t i*Z t i j) v vl l lp lm vc hi
  obtain ⟨J,α,LA,a0,a1,L0,ba,zero,sc,dp,e⟩ := full_span_balance_from_stable_weights_density
    (fun t=>Z (t+U)) (fun t=>w (t+U)) (fun t=>N (t+U)) lam (fun t=>s (t+U)) C
    (fun t=>w0 (t+U)) lam0 (fun t=>n0 (t+U)) (fun t=>s0 (t+U)) C0 l lp lim nv np
    (fun i=>convergence_after_common_tail _ _ (nL i) U)
    (fun i=>convergence_after_common_tail _ _ (ns i) U) lamZ
  refine ⟨J,U,α,LA,a0,a1,L0,ba,?_ ,sc,fun t=>lam (t+J),fun t=>lam0 _,
    fun i=>convergence_after_common_tail _ _ (lim i) J,dp,e⟩
  intro t j
  rw [dot_coordinates]
  exact congrFun (zero t) j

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
