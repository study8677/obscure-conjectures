import AWGNSingletonDeletionEnergy
import AWGNGeneralSixthSquareLower

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum finSum_succ finSum_le finSum_nonneg finSum_add)

/-- Seventh diagonal, when the limiting code has a singleton orthogonal to all
remaining sites. Removing it preserves the sixth-diagonal lower bound. -/
theorem seventh_diagonal_singleton_at_zero {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((((r+r)+1)+1)+1)→Fin ((((r+2)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (hsmall : ∀ i : Fin (((r+r)+1)+1),RealConverges (fun t=>dot (X t i.succ) (X t 0)) 0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  intro ε he
  classical
  let m : R := ((((r+r)+1)+1:Nat):R)
  let C := 7*K*m*m
  have m0 : 0≤m := nat_real_nonnegative _
  have C0 : 0≤C := by
    have H := AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (show 0≤(7:R) by grind) hk) m0) m0
    exact H
  let Q := 4*(ε+C+1)
  have Qp : 0<Q := by dsimp [Q];grind
  let δ := ε/Q
  have δQ : δ*Q=ε := AwgnFieldToolkit.div_mul_cancel (by grind)
  have δp : 0<δ := by
    have H := inverse_positive_of_positive Q Qp
    have P := AwgnFieldToolkit.mul_pos he H
    dsimp [δ]
    grind
  have δU : δ≤1/4 := by
    apply PlanarAux.planar_le_of_pos_mul_right Qp
    rw [δQ]
    dsimp [Q]
    grind
  have δC : C*δ≤ε/2 := by
    have H := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt δp) (show 0≤ε+C+1 by grind)
    have J := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt δp) (show 0≤ε+1 by grind)
    dsimp [Q] at δQ
    grind
  obtain ⟨N,HN⟩ := general_finite_common_tail
    (fun t (i : Fin (((r+r)+1)+1))=>-δ≤dot (X t i.succ) (X t 0) ∧ dot (X t i.succ) (X t 0)≤δ)
    (fun i=>by
      obtain ⟨J,HJ⟩ := hsmall i δ δp
      exact ⟨J,fun t ht=>by have P:=HJ t ht;grind⟩)
  let τ := fun t=>t+N
  have ex t : ∃ Y : Fin (((r+r)+1)+1)→Fin (((r+2)+1)+1)→R,(∀ i,dot (Y i) (Y i)=1) ∧
      ∀ i j,i≠j→(T (τ t)*T (τ t))*dot (Y i) (Y j) ≤
        (T (τ t)*T (τ t))*dot (X (τ t) i.succ) (X (τ t) j.succ)+7*K*δ :=
    singleton_delete_normalized (X (τ t)) _ K δ (hu (τ t))
      (AwgnFieldToolkit.le_of_lt (AwgnFieldToolkit.mul_pos (ht (τ t)) (ht (τ t)))) hk
      (AwgnFieldToolkit.le_of_lt δp) δU (cap (τ t)) (HN (τ t) (by dsimp [τ];omega))
  let Y := fun t=>Classical.choose (ex t)
  have YH t := Classical.choose_spec (ex t)
  have cδ : 0≤7*K*δ := AwgnFieldToolkit.mul_nonneg (by grind) (by grind)
  have cq t i j (ne : i≠j) : (T (τ t)*T (τ t))*dot (Y t i) (Y t j)≤K+7*K*δ := by
    have A := (YH t).2 i j ne
    have B := cap (τ t) i.succ j.succ (fun E=>ne (Fin.succ_inj.mp E))
    grind
  obtain ⟨N₀,L⟩ := sixth_diagonal_square_lower hr Y (fun t=>T (τ t)) (K+7*K*δ)
    (divergence_after_common_tail T hT N) (fun t=>ht (τ t)) (by grind)
    (fun t=>(YH t).1) cq singletonTangentClip singleton_clip_nonneg singleton_clip_tangent
    (ε/2) (by grind)
  refine ⟨N₀+N,fun t ht=>?_⟩
  have nT : N₀≤t-N := by omega
  have J := L (t-N) nT
  have E := singleton_clip_energy_comparison (X (τ (t-N))) (Y (t-N)) _ _ cδ
    φ hφ0 hφ1 (YH (t-N)).2
  have Teq : τ (t-N)=t := by dsimp [τ];omega
  rw [Teq] at J E
  dsimp [C,m] at δC
  grind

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
