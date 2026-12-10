import AWGNRetunedCompanionOwnScores
import AWGNFiniteOwnerCoefficientTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg)

theorem vanishing_companion_finite_axis_coefficient {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (Q Z : Nat→Fin d→R) (z : Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (h0 : CoordinateIndependent W0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (QL : ∀ j,RealConverges (fun t=>Q t j) 0)
    (ZL : ∀ j,RealConverges (fun t=>Z t j) (z j))
    (s : Nat→R) (N : Nat→Fin n→R) (H K : R)
    (s0 : ∀ t,0≤s t) (H0 : 0≤H) (N0 : ∀ t i,0≤N t i)
    (small : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (gram : ∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t i*N t j)
    (i : Fin n) (F : R) (Nf : ∀ t,N t i≤F)
    (V k : Nat→R) (L : R)
    (rel : RelativeScoreTail V (fun t=>dot (Q t) (Z t)) K)
    (k0 : ∀ t,0≤k t) (kL : RealConverges k L)
    (axis : ∀ t,realAbs (dot (W t i) (Q t))≤k t*s t*(K-V t)) :
    RealConverges V 0 ∧
      ∃ C : Nat→R,(∀ t,0≤C t) ∧ RealConverges C (L*K) ∧
        ∀ t,realAbs (projectionCoefficients (W t) (hW t) (Q t) i)≤s t*C t := by
  have qz := limit_dot _ _ _ _ QL ZL
  rw [dot_comm (fun _=>0),AwgnFieldProjection.dot_zero_right] at qz
  have vL := relative_score_tail_limit rel qz
  refine ⟨vL,?_⟩
  let b := fun t=>k t*(K-V t)
  have b0 t : 0≤b t := mul_nonneg (k0 t) (show 0≤K-V t by have H:=rel.1 t;grind only)
  have bL : RealConverges b (L*K) := by
    have X := limit_mul _ _ _ _ kL (limit_sub _ _ _ _ (limit_const K) vL)
    simpa only [show K-0=K by grind only] using X
  apply finite_owner_small_receiver_projection W W0 Q hW h0 WL QL s N H s0 H0 N0 small gram i F Nf b (L*K) b0 bL
  intro t
  rw [dot_comm]
  have H := axis t
  dsimp [b]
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
