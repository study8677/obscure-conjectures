import AWGNDualPairThreeReferenceBalance
import AWGNNormalPlaneGraph
import AWGNStereographicUpper

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent finSum dot dot_comm)
open AwgnFieldToolkit (mul_pos le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 2500000 in
theorem dual_pair_three_reference_normal_graph
    {n : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (head : ∀ t,TrivialKernel (normalHead (W t)))
    (A B : Nat→Fin 2→Fin (n+3)→R)
    (an : ∀ t i k,dot (A t i) (W t k)=0) (bn : ∀ t i k,dot (B t i) (W t k)=0) (α β : Nat→Fin 2→R) (w u d e : Nat→R)
    (p q v y : Fin 3→R) (c : R)
    (α0 : ∀ t i,0<α t i) (β0 : ∀ t i,0<β t i) (w0 : ∀ t,0<w t) (u0 : ∀ t,0<u t)
    (dL : ∀ j,RealConverges (fun t=>d t*(normalTail (A t 0) j-normalTail (A t 1) j)) (p j))
    (eL : ∀ j,RealConverges (fun t=>e t*(normalTail (B t 0) j-normalTail (B t 1) j)) (q j))
    (aL : ∀ j,RealConverges (fun t=>w t*(α t 0*normalTail (A t 0) j+α t 1*normalTail (A t 1) j)) (v j))
    (bL : ∀ j,RealConverges (fun t=>u t*(β t 0*normalTail (B t 0) j+β t 1*normalTail (B t 1) j)) (y j))
    (smallA : ∀ i,∃ N,∀ t,N≤t→0≤d t/(w t*α t i) ∧ d t/(w t*α t i)≤2)
    (smallB : ∀ i,∃ N,∀ t,N≤t→0≤e t/(u t*β t i) ∧ e t/(u t*β t i)≤2)
    (hi : CoordinateIndependent (Fin.cases p (Fin.cases q (fun _ : Fin 1=>y))))
    (cp : 0<c) (vEq : ∀ j,v j= -(c*y j)) :
    ∃ J : Nat, ∃ δA δB r : Nat→R,
      RealConverges δA 0 ∧ RealConverges δB 0 ∧ RealConverges (fun t=>w (t+J)*r t/u (t+J)) c ∧
      (∀ t,0<r t) ∧
      let sA := fun t=>δA t*d (t+J)/w (t+J)
      let sB := fun t=>δB t*e (t+J)/w (t+J)
      let θ : Nat→Fin 2→R := fun t=>Fin.cases (α (t+J) 0+sA t) (fun _ : Fin 1=>α (t+J) 1-sA t)
      let γ : Nat→Fin 2→R := fun t=>Fin.cases (r t*β (t+J) 0+sB t) (fun _ : Fin 1=>r t*β (t+J) 1-sB t)
      (∀ t i,α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧
      (∀ t i,r t*β (t+J) i/2≤γ t i ∧ γ t i≤2*(r t*β (t+J) i)) ∧
      (∀ t (j : Fin (n+3)),θ t 0*A (t+J) 0 j+θ t 1*A (t+J) 1 j+
        γ t 0*B (t+J) 0 j+γ t 1*B (t+J) 1 j=0) := by
  let A0 := fun t i=>normalTail (A t i)
  let B0 := fun t i=>normalTail (B t i)
  obtain ⟨J,δA,δB,r,dl,el,rl,rp,ha,hb,H⟩ :=
    dual_pair_three_reference_balance A0 B0 α β w u d e p q v y c α0 β0 w0 u0 dL eL aL bL smallA smallB hi cp vEq
  refine ⟨J,δA,δB,r,dl,el,rl,rp,ha,hb,?_⟩
  intro t j
  let θ : Fin 2→R := Fin.cases (α (t+J) 0+δA t*d (t+J)/w (t+J)) (fun _ : Fin 1=>α (t+J) 1-δA t*d (t+J)/w (t+J))
  let γ : Fin 2→R := Fin.cases (r t*β (t+J) 0+δB t*e (t+J)/w (t+J)) (fun _ : Fin 1=>r t*β (t+J) 1-δB t*e (t+J)/w (t+J))
  let f := fun j=>θ 0*A (t+J) 0 j+θ 1*A (t+J) 1 j+γ 0*B (t+J) 0 j+γ 1*B (t+J) 1 j
  have Z : f=(fun _=>0) := by
    apply normal_graph_same_tail (W (t+J)) (head (t+J))
    · intro k
      unfold f
      rw [dot_comm (W (t+J) k),dot_add_left_real,dot_add_left_real,dot_add_left_real,
        dot_scale_left_real,dot_scale_left_real,dot_scale_left_real,dot_scale_left_real,
        an,an,bn,bn]
      grind only
    · intro k
      rw [AwgnFieldProjection.dot_zero_right]
    · funext k
      exact H t k
  exact congrFun Z j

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
