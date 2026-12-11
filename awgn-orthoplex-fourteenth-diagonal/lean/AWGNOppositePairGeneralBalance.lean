import AWGNFullSpanHeavyGeometry
import AWGNSpanningOwnedFinish

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum)
open AwgnFieldToolkit (mul_nonneg mul_pos le_trans)

/-- Balance against a moving normalized reference ray in any dimension.
The residual centroid need not be bounded; its motion is normal to
the reference ray on the full tail. -/
theorem normalized_opposite_pair_balance_general {d : Nat}
    (Y : Nat→Fin 2→Fin d→R) (w N : Nat→Fin 2→R) (s : Nat→R) (C : R)
    (n0 : ∀ t i,0≤N t i) (s0 : ∀ t,0≤s t) (c0 : 0≤C)
    (v : Fin 2→Fin d→R) (nv : Fin 2→R) (np : ∀ i,0<nv i)
    (lp : 0<dot (v 0) (v 0)) (ln : dot (v 1) (v 0)<0)
    (vl : ∀ i j,RealConverges (fun t=>w t i*Y t i j) (v i j))
    (nl : ∀ i,RealConverges (fun t=>w t i*N t i) (nv i))
    (ns : ∀ i,RealConverges (fun t=>s t*N t i) 0) :
    ∃ J : Nat,∃ α : Nat→Fin 2→R,∃ LA : Nat→R,
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,N (t+J) i≤LA t*α t i) ∧
      (∀ t,dot (coordinates (Y (t+J)) (α t)) (fun j=>w (t+J) 0*Y (t+J) 0 j)=0) ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (t+J) i))*s (t+J)*s (t+J)*LA t) 0 := by
  let P := fun t j=>w t 0*Y t 0 j
  let h := fun t i=>dot (Y t i) (P t)
  have hl i : RealConverges (fun t=>w t i*h t i) (dot (v i) (v 0)) := by
    have L := limit_dot _ _ _ _ (vl i) (vl 0)
    have E : (fun t=>dot (fun j=>w t i*Y t i j) (P t))=(fun t=>w t i*h t i) := by
      funext t
      unfold h
      rw [dot_scale_left_real]
    rwa [E] at L
  obtain ⟨J,α,LA,a0,a1,L0,B,cancel,budget⟩ := opposite_convex_weights_common_tail h w N s C
    n0 s0 c0 (dot (v 0) (v 0)) (dot (v 1) (v 0)) lp ln (hl 0) (hl 1) nv nl np ns
  refine ⟨J,α,LA,a0,a1,L0,B,?_,budget⟩
  intro t
  rw [dot_comm,dot_coordinates]
  have E : (fun i=>α t i*dot (P (t+J)) (Y (t+J) i))=(fun i=>α t i*h (t+J) i) := by
    funext i
    unfold h
    rw [dot_comm]
  rw [E,cancel]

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
