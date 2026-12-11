import AWGNRegularPairDeletion
import AWGNGeneralFifthSquareLower

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum finSum_succ finSum_le finSum_nonneg finSum_add)

private theorem seventh_pair_budget_split (a e x z err : R)
    (h : a-e/2≤z) (j : z≤x+err) (f : err≤e/2) : a-e≤x := by
  have q : (e/2)*2=e := AwgnFieldToolkit.div_mul_cancel (by grind)
  grind only

set_option maxHeartbeats 1200000 in
theorem seventh_diagonal_regular_pair_at_zero {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((((r+r)+1)+1)+1)→Fin ((((r+2)+1)+1)+1)→R) (T : Nat→R) (K η : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K) (ηp : 0<η)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (anchor : ∃ N,∀ t,N≤t→
      dot (X t ((0:Fin (((r+r)+1)+1)).succ)) (X t 0)≤0 ∧
      η*η≤1-dot (X t ((0:Fin (((r+r)+1)+1)).succ)) (X t 0)*dot (X t ((0:Fin (((r+r)+1)+1)).succ)) (X t 0))
    (hsmall : ∀ i : Fin ((r+r)+1),RealConverges (fun t=>dot (X t i.succ.succ) (X t 0)) 0)
    (hsmall' : ∀ i : Fin ((r+r)+1),RealConverges (fun t=>dot (X t i.succ.succ) (X t ((0:Fin (((r+r)+1)+1)).succ))) 0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  intro ε he
  let m : R := (((r+r)+1:Nat):R)
  let K1 := K+7*K+(4*K/η)
  have qeq : (4*K/η)*η=4*K := AwgnFieldToolkit.div_mul_cancel (by grind)
  have q0 : 0≤4*K/η := by
    by_cases H : 0≤4*K/η
    · exact H
    · have I := AwgnFieldToolkit.mul_pos (show 0< -(4*K/η) by grind only) ηp
      grind only
  have K10 : 0≤K1 := by dsimp [K1];grind only
  let C := (7*K+7*K1)*m*m
  have m0 : 0≤m := nat_real_nonnegative _
  have C0 : 0≤C := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (show 0≤7*K+7*K1 by grind only) m0) m0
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
  let ηd := 4*(η+1)
  have ηdp : 0<ηd := by dsimp [ηd];grind only
  let δa := η*δ/ηd
  have deq : δa*ηd=η*δ := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have da : 0<δa := by
    have p := AwgnFieldToolkit.mul_pos ηp δp
    by_cases H : 0<δa
    · exact H
    · have P := AwgnFieldToolkit.mul_nonneg (show 0≤ -δa by grind only) (AwgnFieldToolkit.le_of_lt ηdp)
      grind only
  have daU : δa≤δ := by
    have P := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt δp) (show 0≤ηd-η by dsimp [ηd];grind only)
    apply PlanarAux.planar_le_of_pos_mul_right ηdp
    grind only
  have daB : 4*δa/η≤δ := by
    have Q : (4*δa/η)*η=4*δa := AwgnFieldToolkit.div_mul_cancel (by grind only)
    have P := AwgnFieldToolkit.mul_pos da (show 0<η by exact ηp)
    apply PlanarAux.planar_le_of_pos_mul_right ηp
    dsimp [ηd] at deq
    grind only
  obtain ⟨N,HN⟩ := general_finite_common_tail
    (fun t (i : Fin ((r+r)+1))=>-δa≤dot (X t i.succ.succ) (X t 0) ∧ dot (X t i.succ.succ) (X t 0)≤δa)
    (fun i=>by obtain ⟨J,HJ⟩ := hsmall i δa da;exact ⟨J,fun t ht=>by have P:=HJ t ht;grind⟩)
  obtain ⟨N',HN'⟩ := general_finite_common_tail
    (fun t (i : Fin ((r+r)+1))=>-δa≤dot (X t i.succ.succ) (X t ((0:Fin (((r+r)+1)+1)).succ)) ∧
      dot (X t i.succ.succ) (X t ((0:Fin (((r+r)+1)+1)).succ))≤δa)
    (fun i=>by obtain ⟨J,HJ⟩ := hsmall' i δa da;exact ⟨J,fun t ht=>by have P:=HJ t ht;grind⟩)
  obtain ⟨NA,HA⟩ := anchor
  let off := N+N'+NA
  let τ := fun t=>t+off
  let s := fun t=>T (τ t)*T (τ t)
  have S0 t : 0≤s t := AwgnFieldToolkit.le_of_lt (AwgnFieldToolkit.mul_pos (ht _) (ht _))
  have ex t := regular_pair_first_projection (X (τ t)) (s t) K δa η (hu (τ t)) (S0 t) hk
    (AwgnFieldToolkit.le_of_lt da) (AwgnFieldToolkit.le_trans daU δU) ηp (HA (τ t) (by dsimp [τ,off];omega)).1
    (HA (τ t) (by dsimp [τ,off];omega)).2 (cap (τ t))
    (HN (τ t) (by dsimp [τ,off];omega)) (HN' (τ t) (by dsimp [τ,off];omega))
  let Y := fun t=>Classical.choose (ex t)
  have YH t := Classical.choose_spec (ex t)
  let Cap := fun t (i j : Fin (((r+r)+1)+1))=>i≠j→s t*dot (Y t i) (Y t j)≤K1
  have Yc t i j : Cap t i j := by
    refine Fin.cases (motive:=fun i=>Cap t i j) ?_ (fun a=>?_) i
    · refine Fin.cases (motive:=fun j=>Cap t 0 j) ?_ (fun b _=>?_) j
      · exact fun h=>False.elim (h rfl)
      · change s t*dot (Y t 0) (Y t b.succ)≤K1
        rw [AwgnFieldProjection.dot_comm]
        have J := (YH t).2.2.1 b
        dsimp [K1];grind only
    · refine Fin.cases (motive:=fun j=>Cap t a.succ j) (fun _=>?_) (fun b ne=>?_) j
      · change s t*dot (Y t a.succ) (Y t 0)≤K1
        have J := (YH t).2.2.1 a
        dsimp [K1];grind only
      · change s t*dot (Y t a.succ) (Y t b.succ)≤K1
        have H := (YH t).2.1 a b (fun e=>ne (congrArg Fin.succ e))
        change s t*dot (Y t a.succ) (Y t b.succ)≤s t*dot (X (τ t) a.succ.succ) (X (τ t) b.succ.succ)+7*K*δa at H
        have J := cap (τ t) a.succ.succ b.succ.succ (fun e=>ne (Fin.succ_inj.mp e))
        change s t*dot _ _≤K at J
        have D := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show δa≤1 by grind) (show 0≤7*K by grind)
        dsimp [K1];grind only
  have Yδ t (i : Fin ((r+r)+1)) : -δ≤dot (Y t i.succ) (Y t 0) ∧ dot (Y t i.succ) (Y t 0)≤δ := by
    have P := (YH t).2.2.2 i
    exact ⟨by grind only,by grind only⟩
  have ez t := singleton_delete_normalized (Y t) (s t) K1 δ (YH t).1 (S0 t) K10
    (AwgnFieldToolkit.le_of_lt δp) δU (Yc t) (Yδ t)
  let Z := fun t=>Classical.choose (ez t)
  have ZH t := Classical.choose_spec (ez t)
  let E := (7*K+7*K1)*δ
  have E0 : 0≤E := AwgnFieldToolkit.mul_nonneg (by grind) (AwgnFieldToolkit.le_of_lt δp)
  have Zcmp t i j (ne : i≠j) : s t*dot (Z t i) (Z t j) ≤ s t*dot (X (τ t) i.succ.succ) (X (τ t) j.succ.succ)+E := by
    have A := (ZH t).2 i j ne
    have B := (YH t).2.1 i j ne
    change s t*dot (Z t i) (Z t j)≤s t*dot (Y t i.succ) (Y t j.succ)+7*K1*δ at A
    change s t*dot (Y t i.succ) (Y t j.succ)≤s t*dot (X (τ t) i.succ.succ) (X (τ t) j.succ.succ)+7*K*δa at B
    have D := AwgnFieldToolkit.mul_le_mul_of_nonneg_left daU (show 0≤7*K by grind)
    dsimp [E];grind only
  have zcap t i j (ne : i≠j) : s t*dot (Z t i) (Z t j)≤K+E := by
    have A := Zcmp t i j ne
    have B := cap (τ t) i.succ.succ j.succ.succ (fun e=>ne (Fin.succ_inj.mp (Fin.succ_inj.mp e)))
    change s t*dot _ _≤K at B
    grind only
  obtain ⟨N₀,LL⟩ := fifth_diagonal_square_lower hr Z (fun t=>T (τ t)) (K+E)
    (divergence_after_common_tail T hT off) (fun t=>ht (τ t)) (by grind only)
    (fun t=>(ZH t).1) zcap singletonTangentClip singleton_clip_nonneg singleton_clip_tangent
    (ε/2) (by grind)
  refine ⟨N₀+off,fun t ht=>?_⟩
  have nT : N₀≤t-off := by omega
  have L := LL (t-off) nT
  have F := regular_pair_clip_energy_comparison (X (τ (t-off))) (Z (t-off)) (s (t-off)) E E0
    φ hφ0 hφ1 (Zcmp (t-off))
  have Teq : τ (t-off)=t := by dsimp [τ];omega
  dsimp [s] at F
  rw [Teq] at L F
  have ef : ((((r+r)+1:Nat):R))*((((r+r)+1:Nat):R))*E=C*δ := by
    dsimp [C,m,E]
    grind only
  rw [ef] at F
  exact seventh_pair_budget_split (4*((((r-2):Nat):R)*(((r-2):Nat):R)-(((r-2):Nat):R))) ε _ _ _ L F δC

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
