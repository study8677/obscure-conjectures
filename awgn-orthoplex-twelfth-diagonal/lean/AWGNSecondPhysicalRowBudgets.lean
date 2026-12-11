import AWGNSecondBalanceCrossRates
import AWGNSecondBalanceExternalTransfer
import AWGNActualMixedPairSingleton

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale finSum_nonneg finSum_le)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans le_of_lt)

theorem positive_scale_le_cancel {a b c : R} (cp : 0<c) (H : c*a≤c*b) : a≤b := by
  by_cases E : a≤b
  · exact E
  · have J := AwgnFieldToolkit.mul_pos cp (show 0<a-b by grind only)
    grind only

theorem mul_bound_lift {a b c d : R} (a0 : 0≤a) (d0 : 0≤d)
    (ac : a≤c) (bd : b≤d) : a*b≤c*d :=
  le_trans (mul_le_mul_of_nonneg_left bd a0) (mul_le_mul_of_nonneg_right ac d0)

theorem finSum_bound_double {a : Nat} (θ α N : Fin a→R)
    (hi : ∀ i,θ i≤2*α i) (n0 : ∀ i,0≤N i) :
    finSum (fun i=>θ i*N i)≤2*finSum (fun i=>α i*N i) := by
  have H := finSum_le (fun i=>θ i*N i) (fun i=>2*(α i*N i)) (fun i=>by
    have J := mul_le_mul_of_nonneg_right (hi i) (n0 i)
    grind only)
  rwa [finSum_scale] at H

set_option maxHeartbeats 2200000 in
/-- Pointwise union-row bookkeeping. The input weights are unnormalized:
a common factor cancels from both sides of each row comparison. -/
theorem second_balance_union_row_budget {r v d : Nat}
    (EA : Fin r→Fin d→R) (EB : Fin v→Fin d→R)
    (X : Fin 2→Fin d→R) (Y : Fin d→R) (ρ : Fin r→Fin 2)
    (α θ N : Fin 2→R) (q s LA H Q S G K : R)
    (qp : 0<q) (s0 : 0≤s) (la0 : 0≤LA) (H0 : 0≤H) (Q0 : 0≤Q) (S0 : 0≤S) (G0 : 0≤G)
    (αp : ∀ i,0<α i) (N0 : ∀ i,0≤N i)
    (θlo : ∀ i,α i/2≤θ i) (θhi : ∀ i,θ i≤2*α i)
    (bal : ∀ i,N i≤LA*α i)
    (upper : ∀ i,dot (X i) Y≤K)
    (gAA : ∀ i j,realAbs (axisDefect (AwgnFieldProjection.joinVectors EA EB) (Fin.castAdd v i) (Fin.castAdd v j))≤
       (H*(s*s))*N (ρ i)*N (ρ j))
    (gBB : ∀ i j,axisDefect (AwgnFieldProjection.joinVectors EA EB) (Fin.natAdd r i) (Fin.natAdd r j)=0)
    (gAB : ∀ i j,realAbs (axisDefect (AwgnFieldProjection.joinVectors EA EB) (Fin.castAdd v i) (Fin.natAdd r j))≤
       (G*(s*s))*(K-dot (X (ρ i)) Y))
    (gBA : ∀ i j,realAbs (axisDefect (AwgnFieldProjection.joinVectors EA EB) (Fin.natAdd r j) (Fin.castAdd v i))≤
       (G*(s*s))*(K-dot (X (ρ i)) Y))
    (xAA : ∀ i j,realAbs (dot (EA i) (X j))≤(Q*s)*N (ρ i)*N j)
    (xAB : ∀ i,realAbs (dot (EA i) Y)≤(S*s)*(K-dot (X (ρ i)) Y))
    (xBA : ∀ i j,realAbs (dot (EB i) (X j))≤(S*s)*(K-dot (X j) Y))
    (xBB : ∀ i,dot (EB i) Y=0) :
    let E := AwgnFieldProjection.joinVectors EA EB
    let u : Fin (r+v)→R := Fin.addCases (fun i=>θ (ρ i)) (fun _=>q)
    let U := fun j=>coordinates X θ j+q*Y j
    let PN := finSum (fun i=>α i*N i)
    let Δ := finSum (fun i=>α i*(K-dot (X i) Y))
    let ca := fun i=>s*s*q*Δ/(α i*α i)
    let cb := s*s*Δ/q
    let old := s*s*LA*PN
    let η := 4*(r:R)*H*old+2*(v:R)*G*(ca 0+ca 1)+2*(r:R)*G*cb
    let rhs := 4*Q*old+2*S*(ca 0+ca 1)+2*S*cb
    (∀ i,finSum (fun j=>realAbs (axisDefect E i j)*u j)≤η*u i) ∧
    (∀ i,s*realAbs (dot (E i) U)≤rhs*u i) := by
  intro E u U PN Δ ca cb old η rhs
  let D := fun i=>K-dot (X i) Y
  have d0 i : 0≤D i := by have Z:=upper i;unfold D;grind only
  have Δ0 : 0≤Δ := finSum_nonneg _ (fun i=>mul_nonneg (le_of_lt (αp i)) (d0 i))
  have PN0 : 0≤PN := finSum_nonneg _ (fun i=>mul_nonneg (le_of_lt (αp i)) (N0 i))
  have s2 := mul_nonneg s0 s0
  have q0 := le_of_lt qp
  have rr := nat_real_nonnegative r
  have vv := nat_real_nonnegative v
  have two0 : (0:R)≤2 := by grind only
  have four0 : (0:R)≤4 := by grind only
  have θ0 i : 0≤θ i := by
    have F := θlo i
    have G := αp i
    grind only
  have caN i : 0≤ca i := by
    have J := mul_nonneg (mul_nonneg s2 q0) Δ0
    have P := AwgnFieldToolkit.mul_pos (αp i) (αp i)
    have non : α i*α i≠0 := by intro hz;rw [hz] at P;grind only
    have ee : ca i*(α i*α i)=s*s*q*Δ := AwgnFieldToolkit.div_mul_cancel non
    have eq : ca i*(α i*α i)=s*s*Δ*q := by grind only
    by_cases K : 0≤ca i
    · exact K
    · have L := AwgnFieldToolkit.mul_pos (show 0< -(ca i) by grind only) P
      grind only
  have cbq : cb*q=s*s*Δ := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have cb0 : 0≤cb := by
    have J := mul_nonneg s2 Δ0
    by_cases K : 0≤cb
    · exact K
    · have L := AwgnFieldToolkit.mul_pos (show 0< -cb by grind only) qp
      grind only
  have old0 : 0≤old := mul_nonneg (mul_nonneg s2 la0) PN0
  have cas i : ca i≤ca 0+ca 1 := by
    refine Fin.cases ?_ (fun j=>?_) i
    · have A := caN 1;grind only
    · have E : j=0 := Fin.ext (by omega)
      rw [E]
      have A := caN 0;grind only
  have caPart i : s*s*q*D i≤2*ca i*θ i := by
    have Dm := second_weight_ancestor_bound α D i (fun i=>le_of_lt (αp i)) d0
    have P := mul_le_mul_of_nonneg_left Dm (mul_nonneg s2 q0)
    have M := mul_le_mul_of_nonneg_left (θlo i) (mul_nonneg (mul_nonneg two0 (caN i)) (le_of_lt (αp i)))
    have non : α i*α i≠0 := by
      intro hz
      have P := AwgnFieldToolkit.mul_pos (αp i) (αp i)
      rw [hz] at P
      grind only
    have ee : ca i*(α i*α i)=s*s*q*Δ := AwgnFieldToolkit.div_mul_cancel non
    have eq : ca i*(α i*α i)=s*s*Δ*q := by grind only
    apply positive_scale_le_cancel (αp i)
    grind only
  have θN : finSum (fun j=>θ j*N j)≤2*PN :=
    finSum_bound_double θ α N (fun i=>θhi i) N0
  have θD : finSum (fun j=>θ j*D j)≤2*Δ :=
    finSum_bound_double θ α D (fun i=>θhi i) d0
  have oldRow i : s*s*N i*finSum (fun j=>θ j*N j)≤4*old*θ i := by
    have M := mul_le_mul_of_nonneg_left θN (mul_nonneg s2 (N0 i))
    have J := mul_le_mul_of_nonneg_right (bal i) (mul_nonneg (mul_nonneg two0 s2) PN0)
    have K := mul_le_mul_of_nonneg_left (θlo i) (mul_nonneg four0 old0)
    grind only
  have RowsN : finSum (fun j=>θ (ρ j)*N (ρ j))≤(r:R)*2*PN :=
    second_weight_repeated_owner_sum α θ N ρ 2 two0 (fun i=>le_of_lt (αp i)) N0 θhi
  have bigAA i :
      finSum (fun j=>realAbs (axisDefect E (Fin.castAdd v i) (Fin.castAdd v j))*θ (ρ j))≤
        (4*(r:R)*H*old)*θ (ρ i) := by
    have T := finSum_le (fun j=>realAbs (axisDefect E (Fin.castAdd v i) (Fin.castAdd v j))*θ (ρ j))
      (fun j=>((H*(s*s))*N (ρ i))*(θ (ρ j)*N (ρ j))) (fun j=>by
        have A := mul_le_mul_of_nonneg_right (gAA i j) (θ0 (ρ j))
        grind only)
    rw [finSum_scale] at T
    have Y := mul_le_mul_of_nonneg_left RowsN (mul_nonneg (mul_nonneg H0 s2) (N0 (ρ i)))
    have JA := mul_le_mul_of_nonneg_right (bal (ρ i))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg H0 s2) rr) two0) PN0)
    have JB := mul_le_mul_of_nonneg_left (θlo (ρ i)) (mul_nonneg (mul_nonneg (mul_nonneg four0 rr) H0) old0)
    grind only
  have bigAB i :
      finSum (fun j=>realAbs (axisDefect E (Fin.castAdd v i) (Fin.natAdd r j))*q)≤
         (2*(v:R)*G*(ca 0+ca 1))*θ (ρ i) := by
    have H := finSum_le (fun j=>realAbs (axisDefect E (Fin.castAdd v i) (Fin.natAdd r j))*q)
      (fun _=>G*(s*s)*D (ρ i)*q) (fun j=>mul_le_mul_of_nonneg_right (gAB i j) q0)
    rw [finSum_const_real] at H
    have L := mul_le_mul_of_nonneg_left (caPart (ρ i)) (mul_nonneg vv G0)
    have M := mul_le_mul_of_nonneg_right (cas (ρ i)) (mul_nonneg (mul_nonneg (mul_nonneg two0 vv) G0) (θ0 (ρ i)))
    grind only
  have bigBA i :
      finSum (fun j=>realAbs (axisDefect E (Fin.natAdd r i) (Fin.castAdd v j))*θ (ρ j))≤
         (2*(r:R)*G*cb)*q := by
    have H := second_balance_cross_row_singleton_to_pair α θ D ρ
      (fun j=>axisDefect E (Fin.natAdd r i) (Fin.castAdd v j)) (G*(s*s)) 2
      (mul_nonneg G0 s2) two0 (fun i=>le_of_lt (αp i)) θ0 d0 θhi (fun j=>gBA j i)
    grind only
  have eAA : 0≤4*(r:R)*H*old := mul_nonneg (mul_nonneg (mul_nonneg four0 rr) H0) old0
  have eAB : 0≤2*(v:R)*G*(ca 0+ca 1) := by
    have T : 0≤ca 0+ca 1 := by have H:=caN 0;have J:=caN 1;grind only
    exact mul_nonneg (mul_nonneg (mul_nonneg two0 vv) G0) T
  have eBA : 0≤2*(r:R)*G*cb := mul_nonneg (mul_nonneg (mul_nonneg two0 rr) G0) cb0
  have rAA : 0≤4*Q*old := mul_nonneg (mul_nonneg four0 Q0) old0
  have rAB : 0≤2*S*(ca 0+ca 1) := by
    have T : 0≤ca 0+ca 1 := by have H:=caN 0;have J:=caN 1;grind only
    exact mul_nonneg (mul_nonneg two0 S0) T
  have rBA : 0≤2*S*cb := mul_nonneg (mul_nonneg two0 S0) cb0
  constructor
  · intro i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · rw [AwgnFieldProjection.finSum_partition]
      simp only [u,Fin.addCases_left,Fin.addCases_right]
      have T := bigAA i
      have X := bigAB i
      have P := mul_nonneg eBA (θ0 (ρ i))
      dsimp [η]
      grind only
    · rw [AwgnFieldProjection.finSum_partition]
      simp only [u,Fin.addCases_left,Fin.addCases_right]
      have K : (fun j=>realAbs (axisDefect E (Fin.natAdd r i) (Fin.natAdd r j))*q)=fun _=>0 := by
        funext j
        unfold E
        rw [gBB]
        simp [realAbs,AwgnFieldToolkit.zero_mul]
      rw [K,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
      have T := bigBA i
      have G := mul_nonneg eAA q0
      have H := mul_nonneg eAB q0
      dsimp [η]
      grind only
  · intro i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simp only [E,u,AwgnFieldProjection.joinVectors,Fin.addCases_left]
      have A : realAbs (dot (EA i) (coordinates X θ))≤(Q*s)*N (ρ i)*finSum (fun j=>θ j*N j) := by
        rw [dot_coordinates]
        have T := abs_sum_of_caps (fun j=>θ j*dot (EA i) (X j))
          (fun j=>((Q*s)*N (ρ i))*(θ j*N j)) (fun j=>by
            have M : realAbs (θ j)≤θ j := by unfold realAbs;simp [θ0 j]
            have J := abs_product_of_caps _ _ _ _ M (xAA i j)
            grind only)
        rwa [finSum_scale] at T
      have B : realAbs (q*dot (EA i) Y)≤q*((S*s)*D (ρ i)) := by
        rw [site_abs_mul_nonnegative _ _ q0]
        exact mul_le_mul_of_nonneg_left (xAB i) q0
      change s*realAbs (dot (EA i) (fun j=>coordinates X θ j+q*Y j))≤_
      rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real]
      have QA := mul_le_mul_of_nonneg_left (oldRow (ρ i)) Q0
      have SB := mul_le_mul_of_nonneg_left (caPart (ρ i)) S0
      have CB := mul_le_mul_of_nonneg_right (cas (ρ i)) (mul_nonneg (mul_nonneg two0 S0) (θ0 (ρ i)))
      have M := mul_nonneg rBA (θ0 (ρ i))
      have A' := realAbs_bounds (dot (EA i) (coordinates X θ))
      have B' := realAbs_bounds (q*dot (EA i) Y)
      have GA := mul_le_mul_of_nonneg_left A s0
      have GB := mul_le_mul_of_nonneg_left B s0
      have hh := AwgnFieldToolkit.mul_le_mul_of_nonneg_left A'.2.1 s0
      have ii := AwgnFieldToolkit.mul_le_mul_of_nonneg_left A'.2.2 s0
      have jj := AwgnFieldToolkit.mul_le_mul_of_nonneg_left B'.2.1 s0
      have kk := AwgnFieldToolkit.mul_le_mul_of_nonneg_left B'.2.2 s0
      dsimp [rhs]
      unfold realAbs
      split <;> grind only
    · simp only [E,u,AwgnFieldProjection.joinVectors,Fin.addCases_right]
      change s*realAbs (dot (EB i) (fun j=>coordinates X θ j+q*Y j))≤_
      rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real,xBB,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero,dot_coordinates]
      have T := abs_sum_of_caps (fun j=>θ j*dot (EB i) (X j)) (fun j=>(S*s)*(θ j*D j)) (fun j=>by
        have M : realAbs (θ j)≤θ j := by unfold realAbs;simp [θ0 j]
        have J := abs_product_of_caps _ _ _ _ M (xBA i j)
        grind only)
      rw [finSum_scale] at T
      have U := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left θD (mul_nonneg S0 s0)) s0
      have TT := mul_le_mul_of_nonneg_left T s0
      have B := mul_nonneg rAA q0
      have C := mul_nonneg rAB q0
      have ultimate : s*((S*s)*(2*Δ))=2*S*cb*q := by
        calc
          _=2*S*(s*s*Δ) := by grind only
          _=2*S*(cb*q) := by rw [cbq]
          _=_ := by grind only
      rw [ultimate] at U
      apply le_trans (le_trans TT U)
      dsimp [rhs]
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
