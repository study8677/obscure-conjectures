import AWGNWeightedRowContraction
import AWGNPairPhysicalMatrix
import AWGNDualThreeBlockRelativeTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_trans)

/-- Diagonally scaled projection, with no ordering or grouping of the
axis rows. The receiver bound may grow with its raw score deficit. -/
theorem scaled_row_balanced_receiver_limit {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (M F : Nat→Fin d→R) (ρ : Nat→Fin n→R) (a b : Nat→R) (K C D : R)
    (ρp : ∀ t i,0<ρ t i) (b0 : ∀ t,0≤b t) (C0 : 0≤C) (D0 : 0≤D)
    (aHalf : ∀ t,a t≤1/2) (bL : RealConverges b 0)
    (small : ∀ t i,finSum (fun j=>realAbs (axisDefect (W t) i j)*ρ t j)≤a t*ρ t i)
    (force : ∀ t i,realAbs (dot (M t) (W t i))≤b t*ρ t i)
    (cap : ∀ t,dot (M t) (F t)≤K)
    (receiver : ∀ t,finSum (fun i=>ρ t i*realAbs (dot (W t i) (F t)))≤
      C*(K-dot (M t) (F t))+D)
    (balance : ∀ t,orthogonalResidual (W t) (hW t) (M t)=(fun _=>0)) :
    RealConverges (fun t=>dot (M t) (F t)) 0 := by
  let c := fun t=>projectionCoefficients (W t) (hW t) (M t)
  have coef t := weighted_row_contraction_solve (ρ t) (fun i=>dot (M t) (W t i)) (c t)
    (axisDefect (W t)) (a t) (b t) (ρp t) (force t) (aHalf t) (small t) (projection_as_gram_solve (W t) (hW t) (M t))
  have repr t : M t=coordinates (W t) (c t) := by
    funext j
    have e := congrFun (balance t) j
    change M t j-coordinates (W t) (c t) j=0 at e
    grind only
  have upper t : realAbs (dot (M t) (F t))≤(2*C*b t)*(K-dot (M t) (F t))+(2*D*b t) := by
    have E : dot (M t) (F t)=finSum (fun j=>c t j*dot (W t j) (F t)) := by
      rw [repr t,dot_comm,dot_coordinates]
      congr 1
      funext j
      rw [dot_comm]
    rw [E]
    have B := abs_sum_of_caps (fun i=>c t i*dot (W t i) (F t)) (fun i=>(2*b t)*(ρ t i*realAbs (dot (W t i) (F t))))
      (fun i=>by
        have D := abs_product_of_caps (c t i) (dot (W t i) (F t)) _ _ (coef t i) AwgnFieldToolkit.le_refl
        exact le_trans D (by grind only))
    rw [finSum_scale] at B
    have rr := mul_le_mul_of_nonneg_left (receiver t) (mul_nonneg (show (0:R)≤2 by grind only) (b0 t))
    exact le_trans B (by rw [←E];grind only)
  apply raw_score_limit_of_projected K 0
    (by exact dual_scale_const_limit b (2*C) bL)
    (by exact dual_scale_const_limit b (2*D) bL)
    (fun t=>mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) C0) (b0 t))
    (fun t=>mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) D0) (b0 t))
    cap (limit_const 0)
  intro t
  rw [show dot (M t) (F t)-(0:R)=dot (M t) (F t) by grind only]
  exact upper t

/-- A convex source deficit pays for any one owned row. Repeated rows are
allowed; the stated constant pays once for each row, not each distinct owner. -/
theorem scaled_receiver_load_from_convex_deficit {n na d : Nat}
    (W : Fin n→Fin d→R) (Z : Fin na→Fin d→R) (F : Fin d→R)
    (own : Fin n→Option (Fin na)) (θ : Fin na→R) (s K C D : R)
    (sp : 0<s) (θp : ∀ i,0<θ i) (mass : finSum θ=1) (C0 : 0≤C) (D0 : 0≤D)
    (cap : ∀ i,dot (Z i) F≤K)
    (sharp : ∀ i j,own i=some j→realAbs (dot (W i) F)≤C*s*(K-dot (Z j) F))
    (free : ∀ i,own i=none→realAbs (dot (W i) F)≤D) :
    let ρ := fun i=>match own i with
      | some j=>θ j/s
      | none=>1
    let M := coordinates Z θ
    (∀ i,0<ρ i) ∧ dot M F≤K ∧
      finSum (fun i=>ρ i*realAbs (dot (W i) F))≤((n:R)*C)*(K-dot M F)+(n:R)*D := by
  intro ρ M
  have θ0 i := AwgnFieldToolkit.le_of_lt (θp i)
  have mCap : dot M F≤K := centroid_dot_cap Z θ F K mass θ0 cap
  have gap : K-dot M F=finSum (fun j=>θ j*(K-dot (Z j) F)) := by
    rw [dot_comm M F]
    unfold M
    rw [dot_coordinates]
    have E : (fun j=>θ j*(K-dot (Z j) F))=
      (fun j=>K*θ j-θ j*dot F (Z j)) := by funext j;rw [dot_comm];grind only
    rw [E,AwgnFieldProjection.finSum_sub,finSum_scale,mass]
    grind only
  have g0 : 0≤K-dot M F := by grind only
  have each j : θ j*(K-dot (Z j) F)≤K-dot M F := by
    rw [gap]
    let f := fun i=>θ i*(K-dot (Z i) F)
    have L := AwgnFieldProjection.finSum_le (fun i=>if i=j then f i else 0) f (fun i=>by
      by_cases H : i=j
      · rw [ite_eq_left H];exact AwgnFieldToolkit.le_refl
      · rw [ite_eq_right H]
        exact mul_nonneg (θ0 i) (by have H:=cap i;grind only))
    rw [AwgnFieldProjection.finSum_single] at L
    exact L
  have pos i : 0<ρ i := by
    cases H:own i with
    | none => simp only [ρ,H];grind only
    | some j =>
      simpa only [ρ,H] using (dual_positive_quantities_nonzero _ _ (θp j) sp).2.2.2
  refine ⟨pos,mCap,?_⟩
  have per i : ρ i*realAbs (dot (W i) F)≤C*(K-dot M F)+D := by
    cases H:own i with
    | none =>
      have E:=free i H
      have P:=mul_nonneg C0 g0
      simp only [ρ,H,Lean.Grind.Semiring.one_mul]
      grind only
    | some j =>
      have P:=mul_le_mul_of_nonneg_left (sharp i j H) (AwgnFieldToolkit.le_of_lt (pos i))
      have Q:=mul_le_mul_of_nonneg_left (each j) C0
      have A:=AwgnFieldToolkit.div_mul_cancel (a:=θ j) (show s≠0 by grind only)
      simp only [ρ,H] at P ⊢
      calc
        _≤(θ j/s)*(C*s*(K-dot (Z j) F)) := P
        _=C*(θ j*(K-dot (Z j) F)) := by grind only
        _≤C*(K-dot M F) := Q
        _≤_ := by grind only
  have L := AwgnFieldProjection.finSum_le _ _ per
  rw [finSum_const_real] at L
  exact le_trans L (by grind only)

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
