import AWGNSecondUnionFrame
import AWGNActualMixedPairSingleton

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (mul_le_mul_of_nonneg_left)

theorem normalized_physical_owner_orthogonality {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (N : Nat→Fin n→R) (s : Nat→R) (Q : R)
    (NL : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (X : Nat→Fin d→R) (w M : Nat→R) (v : Fin d→R) (l : R)
    (w0 : ∀ t,0≤w t) (wM : RealConverges (fun t=>w t*M t) l)
    (vL : ∀ j,RealConverges (fun t=>w t*X t j) (v j))
    (xc : ∀ t i,realAbs (dot (X t) (W t i))≤Q*(s t*N t i)*M t) :
    ∀ i,dot (W0 i) v=0 := by
  intro i
  have G := limit_mul _ _ _ _ (limit_const Q) (NL i)
  rw [AwgnFieldToolkit.mul_zero] at G
  have H := limit_mul _ _ _ _ G wM
  rw [AwgnFieldToolkit.zero_mul] at H
  apply frame_zero_limit_of_absolute_envelope _ _ _ (limit_dot _ _ _ _ (WL i) vL) H
  refine ⟨0,fun t _=>?_⟩
  rw [dot_scale_right_real,site_abs_mul_nonnegative _ _ (w0 t),dot_comm]
  have T := mul_le_mul_of_nonneg_left (xc t i) (w0 t)
  grind only

theorem physical_owner_orthonormal_limit {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (N : Nat→Fin n→R) (s : Nat→R) (H : R)
    (NL : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (gc : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*N t i)*(s t*N t j)) :
    (∀ i,dot (W0 i) (W0 i)=1) ∧ (∀ i j,i≠j→dot (W0 i) (W0 j)=0) := by
  classical
  have gd i j : axisDefect W0 i j=0 := by
    have G := limit_mul _ _ _ _ (limit_const H) (NL i)
    rw [AwgnFieldToolkit.mul_zero] at G
    have HH := limit_mul _ _ _ _ G (NL j)
    rw [AwgnFieldToolkit.zero_mul] at HH
    exact frame_zero_limit_of_absolute_envelope _ _ _ (limit_sub _ _ _ _ (limit_const (if i=j then (1:R) else 0))
      (limit_dot _ _ _ _ (WL i) (WL j))) HH ⟨0,fun t _=>gc t i j⟩
  constructor
  · intro i
    have E := gd i i
    rw [axisDefect,ite_eq_left rfl] at E
    grind only
  · intro i j ne
    have E := gd i j
    rw [axisDefect,ite_eq_right ne] at E
    grind only

theorem independent_subframe_of_orthonormal {n r d : Nat}
    (V : Fin n→Fin d→R) (p : Fin r→Fin n) (pinj : ∀ i j,p i=p j→i=j)
    (hu : ∀ i,dot (V i) (V i)=1) (ho : ∀ i j,i≠j→dot (V i) (V j)=0) :
    CoordinateIndependent (fun i=>V (p i)) := by
  apply AwgnFieldProjection.orthogonal_independent
  · intro i
    change dot (V (p i)) (V (p i))≠0
    rw [hu]
    grind only
  · intro i j ne
    exact ho _ _ (fun e=>ne (pinj _ _ e))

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
