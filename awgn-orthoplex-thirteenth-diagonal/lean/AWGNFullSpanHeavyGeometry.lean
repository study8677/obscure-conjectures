import AWGNFullSpanHeavyBalance
import AWGNCanonicalNormalProjectionInputs

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_pos le_trans)

theorem positive_full_span_polar_zero {d : Nat} (v : Fin (d+1)→Fin d→R) (l : Fin (d+1)→R)
    (lp : ∀ i,0<l i) (zero : coordinates v l=fun _=>0)
    (hi : CoordinateIndependent (fun i=>Fin.cases (1:R) (v i)))
    (x : Fin d→R) (off : ∀ i,dot x (v i)≤0) : x=fun _=>0 := by
  have W := AwgnFieldProjection.dot_coordinates v l x
  rw [zero,AwgnFieldProjection.dot_zero_right] at W
  have all i : dot x (v i)=0 := by
    by_cases h : dot x (v i)=0
    · exact h
    · have K := finite_sum_entry_le (fun j=>l j*(-dot x (v j)))
        (fun j=>mul_nonneg (AwgnFieldToolkit.le_of_lt (lp j)) (by have H:=off j;grind only)) i
      have E : (fun j=>l j*(-dot x (v j)))=(fun j=>(-1:R)*(l j*dot x (v j))) := by funext j;grind only
      rw [E,AwgnFieldProjection.finSum_scale,←W,AwgnFieldToolkit.mul_zero] at K
      have M := mul_pos (lp i) (show 0< -dot x (v i) by have H:=off i;grind only)
      grind only
  obtain ⟨c,hc⟩ := AwgnFieldProjection.basis_spans (fun i=>Fin.cases (1:R) (v i)) hi (Fin.cases 0 x)
  have H : coordinates v c=x := by
    funext j
    exact congrFun hc j.succ
  have E : dot x x=0 := by
    conv => lhs; rhs; rw [←H]
    rw [AwgnFieldProjection.dot_coordinates]
    simp only [all,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  exact funext (AwgnFieldProjection.dot_self_eq_zero _ E)

theorem full_span_moving_normal_balance {m d : Nat}
    (W : Nat→Fin m→Fin (m+d)→R) (hhead : ∀ t,TrivialKernel (normalHead (W t)))
    (Y : Nat→Fin (d+1)→Fin (m+d)→R) (on : ∀ t i j,dot (Y t i) (W t j)=0)
    (w N : Nat→Fin (d+1)→R) (s : Nat→R) (C : R)
    (w0 : ∀ t i,0<w t i)
    (n0 : ∀ t i,0≤N t i) (s0 : ∀ t,0≤s t) (C0 : 0≤C)
    (v : Fin (d+1)→Fin d→R)
    (vl : ∀ i j,RealConverges (fun t=>w t i*normalTail (Y t i) j) (v i j))
    (l : Fin (d+1)→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lc : coordinates v l=fun _=>0)
    (hi : CoordinateIndependent (fun i=>Fin.cases (1:R) (v i)))
    (nv : Fin (d+1)→R) (np : ∀ i,0<nv i) (nL : ∀ i,RealConverges (fun t=>w t i*N t i) (nv i))
    (ns : ∀ i,RealConverges (fun t=>s t*N t i) 0) :
    ∃ J U : Nat,∃ α : Nat→Fin (d+1)→R,∃ LA : Nat→R,
      let τ := fun t : Nat=>(t+J)+U
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,N (τ t) i≤LA t*α t i) ∧
      (∀ t,coordinates (Y (τ t)) (α t)=fun _=>0) ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (τ t) i))*s (τ t)*s (τ t)*LA t) 0 := by
  let Z := fun t i=>normalTail (Y t i)
  obtain ⟨U,lam,lim,lam0,lam1,lamZ⟩ := stable_positive_barycentric_weights
    (fun t i j=>w t i*Z t i j) v vl l lp lm lc hi
  obtain ⟨J,α,LA,a0,a1,L0,ba,zero,sc⟩ := full_span_balance_from_stable_weights
    (fun t=>Z (t+U)) (fun t=>w (t+U)) (fun t=>N (t+U)) lam (fun t=>s (t+U)) C
    (fun t=>w0 (t+U)) lam0 (fun t=>n0 (t+U)) (fun t=>s0 (t+U)) C0 l lp lim nv np
    (fun i=>convergence_after_common_tail _ _ (nL i) U)
    (fun i=>convergence_after_common_tail _ _ (ns i) U) lamZ
  refine ⟨J,U,α,LA,a0,a1,L0,ba,?_,sc⟩
  intro t
  let τ := (t+J)+U
  apply normal_graph_same_tail (W τ) (hhead τ) (coordinates (Y τ) (α t)) (fun _=>0)
  · intro j
    rw [AwgnFieldProjection.dot_coordinates]
    have E : (fun i=>α t i*dot (W τ j) (Y τ i))=fun _=>0 := by
      funext i
      rw [AwgnFieldProjection.dot_comm,on,AwgnFieldToolkit.mul_zero]
    rw [E,AwgnFieldProjection.finSum_zero]
  · intro j
    rw [AwgnFieldProjection.dot_zero_right]
  · exact zero t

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
