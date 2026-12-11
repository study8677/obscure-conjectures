import AWGNSingletonDeletionGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum finSum_succ finSum_le finSum_nonneg finSum_add)

noncomputable def singletonTangentClip (x : R) : R := by
  classical
  exact if 0≤1+x then 1+x else 0

theorem singleton_clip_nonneg (x : R) : 0≤singletonTangentClip x := by
  unfold singletonTangentClip
  split <;> grind

theorem singleton_clip_tangent (x : R) : 1+x≤singletonTangentClip x := by
  unfold singletonTangentClip
  split <;> grind

theorem singleton_clip_energy_comparison {m d : Nat}
    (X : Fin (m+1)→Fin (d+1)→R) (Y : Fin m→Fin d→R)
    (s E : R) (hE : 0≤E)
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a)
    (H : ∀ i j,i≠j→s*dot (Y i) (Y j)≤s*dot (X i.succ) (X j.succ)+E) :
    orderedTangentEnergy singletonTangentClip s Y≤
      orderedTangentEnergy φ s X+(m:R)*(m:R)*E := by
  classical
  let A (i j : Fin m) : R := if i=j then 0 else singletonTangentClip (s*dot (Y i) (Y j))
  let B (i j : Fin (m+1)) : R := if i=j then 0 else φ (s*dot (X i) (X j))
  have B0 i j : 0≤B i j := by
    unfold B
    split
    · grind
    · exact φ0 _
  have hAB i j : A i j≤B i.succ j.succ+E := by
    by_cases x : i=j
    · subst j
      simp [A,B] <;> grind
    · have J := H i j x
      have K := φ1 (s*dot (X i.succ) (X j.succ))
      have M := φ0 (s*dot (X i.succ) (X j.succ))
      have ne : i.succ≠j.succ := fun y=>x (Fin.succ_inj.mp y)
      simp only [A,B,x,ne,ite_false]
      unfold singletonTangentClip
      split <;> grind
  have ineq i := finSum_le (A i) (fun j=>B i.succ j.succ+E) (hAB i)
  have P := finSum_le (fun i=>finSum (A i))
    (fun i=>finSum (fun j=>B i.succ j.succ)+(m:R)*E) (fun i=>by
      have C := ineq i
      simpa only [finSum_add,finSum_const_real] using C)
  rw [finSum_add,finSum_const_real] at P
  have hr := finSum_le (fun i=>finSum (fun j=>B i.succ j.succ))
    (fun i=>finSum (B i.succ)) (fun i=>by
      rw [finSum_succ]
      have Q := B0 i.succ 0
      grind)
  have ht : finSum (fun i=>finSum (B i.succ))≤finSum (fun i=>finSum (B i)) := by
    conv => rhs; rw [finSum_succ]
    have Q := finSum_nonneg (B 0) (B0 0)
    grind
  change finSum (fun i=>finSum (A i))≤finSum (fun i=>finSum (B i))+(m:R)*(m:R)*E
  grind

/-- Fifth diagonal, when the limiting code has a singleton orthogonal to all
remaining sites. Removing it preserves the fourth-diagonal lower bound. -/
theorem fifth_diagonal_singleton_at_zero {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((r+r)+1)→Fin ((r+2)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (hsmall : ∀ i : Fin (r+r),RealConverges (fun t=>dot (X t i.succ) (X t 0)) 0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  intro ε he
  classical
  let m : R := ((r+r:Nat):R)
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
    (fun t (i : Fin (r+r))=>-δ≤dot (X t i.succ) (X t 0) ∧ dot (X t i.succ) (X t 0)≤δ)
    (fun i=>by
      obtain ⟨J,HJ⟩ := hsmall i δ δp
      exact ⟨J,fun t ht=>by have P:=HJ t ht;grind⟩)
  let τ := fun t=>t+N
  have ex t : ∃ Y : Fin (r+r)→Fin (r+2)→R,(∀ i,dot (Y i) (Y i)=1) ∧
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
  obtain ⟨N₀,L⟩ := fourth_diagonal_square_lower hr Y (fun t=>T (τ t)) (K+7*K*δ)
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
