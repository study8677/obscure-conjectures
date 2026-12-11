import AWGNCoupledProjectionCharge
import AWGNCompanionFullProjectionTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans div_mul_cancel)

set_option maxHeartbeats 5100000 in
theorem coupled_physical_owner_normalized_deficit_charge {n a k d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (Y : Nat→Fin k→Fin d→R)
    (A : Fin n→Option (Fin a)) (B : Fin n→Option (Fin k))
    (θ : Nat→Fin a→R) (b : Nat→Fin n→R) (z : Nat→Fin k→R)
    (s eps : Nat→R) (K C : R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (e0 : ∀ t,0≤eps t) (eL : RealConverges eps 0)
    (C0 : 0≤C) (bp : ∀ t i,0<b t i) (zp : ∀ t i,0<z t i)
    (bl : ∀ i,RealConverges (fun t=>s t/b t i) 0)
    (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (ow : ∀ t i j,B i=some j→b t i=z t j)
    (cap : ∀ t i j,dot (Z t i) (Y t j)≤K)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤C*(s t*s t)*(1/b t i)*(1/b t j))
    (axisB : ∀ t i p j,B i=some p→realAbs (dot (W t i) (Z t j))≤C*s t*(K-dot (Z t j) (Y t p)))
    (cross : ∀ t i j p q,B i=some p→B j=none→A j=some q→
      realAbs (axisDefect (W t) i j)≤C*(s t*s t)*(K-dot (Z t q) (Y t p)))
    (axisA : ∀ t i j p,B i=none→A i=some p→
      realAbs (dot (W t i) (Y t j))≤C*s t*(K-dot (Z t p) (Y t j)))
    (coarseY : ∀ t i j,realAbs (dot (W t i) (Y t j))≤C*s t*(1/b t i)*(1/z t j))
    (freeN : ∀ t i,B i=none→A i=none→1/b t i≤C)
    (freeY : ∀ t i j,B i=none→A i=none→realAbs (z t j*dot (W t i) (Y t j))≤C) :
    let U := fun t=>coordinates (Z t) (θ t)
    let x := fun t=>projectionCoefficients (W t) (hw t) (U t)
    (∀ t i j,B i=none→A i=some j→realAbs (x t i)≤eps t*(θ t j/s t)) →
    (∀ t i,B i=none→A i=none→realAbs (x t i)≤eps t) →
    let D := fun t j=>z t j*(K-dot (U t) (Y t j))
    let P := fun t j=>z t j*(K-dot (orthogonalResidual (W t) (hw t) (U t))
      (orthogonalResidual (W t) (hw t) (Y t j)))
    ∃ J : Nat,∃ e a : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤a t) ∧
      RealConverges e 0 ∧ RealConverges a 0 ∧
      ∀ t j,realAbs (D (t+J) j-P (t+J) j)≤e t*finSum (D (t+J))+a t := by
  intro U x ownx freex D P
  let E := fun t=>axisDefect (W t)
  let inactive := fun i=>(B i).isSome
  let T := fun t=>finSum (D t)
  let rhs := fun t i=>dot (U t) (W t i)
  let g := fun t j i=>z t j*dot (W t i) (Y t j)
  have defSum t j : K-dot (U t) (Y t j)=finSum (fun i=>θ t i*(K-dot (Z t i) (Y t j))) := by
    rw [dot_comm (U t)]
    dsimp only [U]
    rw [AwgnFieldProjection.dot_coordinates]
    have X : (fun i=>θ t i*(K-dot (Z t i) (Y t j)))=
        (fun i=>K*θ t i-θ t i*dot (Y t j) (Z t i)) := by
      funext i;rw [dot_comm (Y t j)];grind only
    rw [X,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,θ1]
    grind only
  have d0 t i j : 0≤θ t i*(K-dot (Z t i) (Y t j)) :=
    mul_nonneg (θ0 t i) (by have H:=cap t i j;grind only)
  have one t i j : θ t i*(K-dot (Z t i) (Y t j))≤K-dot (U t) (Y t j) := by
    rw [defSum];exact nonnegative_finSum_term_le _ (fun i=>d0 t i j) i
  have D0 t j : 0≤D t j := by
    dsimp only [D];rw [defSum]
    exact mul_nonneg (le_of_lt (zp t j)) (AwgnFieldProjection.finSum_nonneg _ (fun i=>d0 t i j))
  have T0 t : 0≤T t := AwgnFieldProjection.finSum_nonneg _ (D0 t)
  have DT t j : D t j≤T t := nonnegative_finSum_term_le _ (D0 t) j
  have negS t : 0≤s t := le_of_lt (sp t)
  have C' : 0≤C+C*C := by have H:=mul_nonneg C0 C0;grind only
  let CA := C+C*C
  have CCA : C≤CA := by have H:=mul_nonneg C0 C0;dsimp [CA];grind only
  have non t i : 0≤1/b t i := le_of_lt (inverse_positive_of_positive _ (bp t i))
  have nonZ t i : 0≤1/z t i := le_of_lt (inverse_positive_of_positive _ (zp t i))
  have f t i (I : inactive i=true) : b t i*realAbs (rhs t i)≤CA*s t*T t := by
    cases O:B i with
    | none => simp only [inactive,O,Option.isSome_none,Bool.false_eq_true] at I
    | some j =>
      have G := abs_sum_of_caps (fun l=>θ t l*dot (W t i) (Z t l))
        (fun l=>(C*s t)*(θ t l*(K-dot (Z t l) (Y t j)))) (fun l=>by
          have J := mul_le_mul_of_nonneg_left (axisB t i j l O) (θ0 t l)
          rw [site_abs_mul_nonnegative _ _ (θ0 t l)]
          exact le_trans J (by grind only))
      rw [AwgnFieldProjection.finSum_scale,←defSum,←AwgnFieldProjection.dot_coordinates] at G
      rw [dot_comm (W t i)] at G
      have P := mul_le_mul_of_nonneg_left G (le_of_lt (bp t i))
      have E := mul_le_mul_of_nonneg_left (DT t j) (mul_nonneg C0 (negS t))
      have F := mul_le_mul_of_nonneg_right CCA (mul_nonneg (negS t) (T0 t))
      dsimp only [rhs,U,D] at *
      rw [ow _ _ _ O] at P
      rw [ow _ _ _ O]
      change z t j*realAbs (rhs t i)≤CA*s t*T t
      calc
        _ ≤ z t j*((C*s t)*(K-dot (U t) (Y t j))) := P
        _ = (C*s t)*(z t j*(K-dot (U t) (Y t j))) := by grind only
        _ ≤ (C*s t)*T t := E
        _ = C*(s t*T t) := by grind only
        _ ≤ CA*(s t*T t) := F
        _ = _ := by grind only
  have out t i j (I : inactive i=true) (J : inactive j=false) :
      b t i*realAbs (E t i j*x t j)≤eps t*(CA*s t*T t+CA*(s t*s t)) := by
    have BJ : B j=none := by
      cases h:B j
      · rfl
      · simp only [inactive,h,Option.isSome_some,Bool.true_eq_false] at J
    cases O:B i with
    | none => simp only [inactive,O,Option.isSome_none,Bool.false_eq_true] at I
    | some p =>
      cases OA:A j with
      | none =>
        have H := abs_product_of_caps _ _ _ _ (coarse t i j) (freex t j BJ OA)
        have G := mul_le_mul_of_nonneg_left H (le_of_lt (bp t i))
        have n := freeN t j BJ OA
        have U := mul_le_mul_of_nonneg_right n (mul_nonneg (mul_nonneg C0 (mul_nonneg (negS t) (negS t))) (e0 t))
        have Bc := div_mul_cancel (a:=1) (show b t i≠0 by have h:=bp t i;grind only)
        have K0 := mul_nonneg (mul_nonneg C' (negS t)) (T0 t)
        have H0 := mul_le_mul_of_nonneg_right (show C*C≤CA by dsimp only [CA];grind only)
          (mul_nonneg (mul_nonneg (negS t) (negS t)) (e0 t))
        dsimp only [E] at G ⊢
        calc
          _ ≤ b t i*((C*(s t*s t)*(1/b t i)*(1/b t j))*eps t) := G
          _ = (1/b t j)*(C*(s t*s t)*eps t) := by grind only
          _ ≤ C*(C*(s t*s t)*eps t) := U
          _ = (C*C)*((s t*s t)*eps t) := by grind only
          _ ≤ CA*((s t*s t)*eps t) := H0
          _ ≤ _ := by have H:=mul_nonneg (e0 t) K0;grind only
      | some q =>
        have G := abs_product_of_caps _ _ _ _ (cross t i j p q O BJ OA) (ownx t j q BJ OA)
        have P := mul_le_mul_of_nonneg_left G (le_of_lt (bp t i))
        have S := div_mul_cancel (a:=θ t q) (show s t≠0 by have H:=sp t;grind only)
        have T' := mul_le_mul_of_nonneg_left (one t q p) (le_of_lt (zp t p))
        have H := le_trans T' (DT t p)
        have V := mul_le_mul_of_nonneg_left H (mul_nonneg (e0 t) (mul_nonneg C0 (negS t)))
        have U := mul_le_mul_of_nonneg_right CCA (mul_nonneg (e0 t) (mul_nonneg (negS t) (T0 t)))
        have Z1 := mul_nonneg (e0 t) (mul_nonneg C' (mul_nonneg (negS t) (negS t)))
        dsimp only [E,D] at *
        rw [ow _ _ _ O] at P
        rw [ow _ _ _ O]
        calc
          _ ≤ z t p*((C*(s t*s t)*(K-dot (Z t q) (Y t p)))*(eps t*(θ t q/s t))) := P
          _ = (eps t*(C*s t))*(z t p*(θ t q*(K-dot (Z t q) (Y t p)))) := by grind only
          _ ≤ (eps t*(C*s t))*T t := V
          _ = C*(eps t*(s t*T t)) := by grind only
          _ ≤ CA*(eps t*(s t*T t)) := U
          _ ≤ _ := by grind only
  have recvI t q i (_ : inactive i=true) : realAbs (g t q i)≤CA*s t/b t i := by
    dsimp only [g]
    rw [site_abs_mul_nonnegative _ _ (le_of_lt (zp t q))]
    have H := mul_le_mul_of_nonneg_left (coarseY t i q) (le_of_lt (zp t q))
    have D := div_mul_cancel (a:=1) (show z t q≠0 by have H:=zp t q;grind only)
    have P := mul_le_mul_of_nonneg_right CCA (mul_nonneg (negS t) (non t i))
    calc
      _ ≤ z t q*((C*s t)*(1/b t i)*(1/z t q)) := H
      _ = C*(s t*(1/b t i)) := by grind only
      _ ≤ CA*(s t*(1/b t i)) := P
      _ = _ := by grind only
  have recvO t q i (I : inactive i=false) : realAbs (x t i*g t q i)≤eps t*(CA*T t+CA) := by
    have bi : B i=none := by
      cases h:B i
      · rfl
      · simp only [inactive,h,Option.isSome_some,Bool.true_eq_false] at I
    cases O:A i with
    | none =>
      have H := abs_product_of_caps _ _ _ _ (freex t i bi O) (freeY t i q bi O)
      have V := mul_nonneg C' (T0 t)
      have P := mul_le_mul_of_nonneg_left CCA (e0 t)
      dsimp only [g]
      calc
        _ ≤ eps t*C := H
        _ = C*eps t := by grind only
        _ ≤ CA*eps t := by grind only
        _ ≤ _ := by
          have Z:=mul_nonneg (e0 t) V
          grind only
    | some j =>
      have Q := mul_le_mul_of_nonneg_left (axisA t i q j bi O) (le_of_lt (zp t q))
      have G : realAbs (g t q i)≤z t q*(C*s t*(K-dot (Z t j) (Y t q))) := by
        dsimp only [g];rw [site_abs_mul_nonnegative _ _ (le_of_lt (zp t q))];exact Q
      have H := abs_product_of_caps _ _ _ _ (ownx t i j bi O) G
      have S := div_mul_cancel (a:=θ t j) (show s t≠0 by have h:=sp t;grind only)
      have J := mul_le_mul_of_nonneg_left (one t j q) (le_of_lt (zp t q))
      have P := le_trans J (DT t q)
      have V := mul_le_mul_of_nonneg_left P (mul_nonneg (e0 t) C0)
      have W := mul_le_mul_of_nonneg_right CCA (mul_nonneg (e0 t) (T0 t))
      dsimp only [D] at *
      calc
        _ ≤ (eps t*(θ t j/s t))*(z t q*(C*s t*(K-dot (Z t j) (Y t q)))) := H
        _ = (eps t*C)*(z t q*(θ t j*(K-dot (Z t j) (Y t q)))) := by grind only
        _ ≤ (eps t*C)*T t := V
        _ = C*(eps t*T t) := by grind only
        _ ≤ CA*(eps t*T t) := W
        _ ≤ _ := by have J:=mul_nonneg (e0 t) C';grind only
  have coarse' t i j : realAbs (E t i j)≤CA*(s t*s t)*(1/b t i)*(1/b t j) := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right CCA (mul_nonneg (negS t) (negS t))) (non t i)) (non t j)
    exact le_trans (coarse t i j) H
  obtain ⟨J,e,a,e0,a0,eL,aL,score⟩ := coupled_projection_charge_from_row_bounds inactive b rhs x E g
    s T eps CA bp negS T0 e0 C' sL eL bl coarse' f out recvI recvO
    (fun t=>projection_as_gram_solve (W t) (hw t) (U t))
  refine ⟨J,e,a,e0,a0,eL,aL,fun t j=>?_⟩
  let k := t+J
  have F : P k j-D k j=finSum (fun i=>x k i*g k j i) := by
    have E := full_projection_score_owner_sum (W k) (hw k) (Y k j) (U k)
    rw [dot_comm (Y k j),dot_comm (orthogonalResidual (W k) (hw k) (Y k j))] at E
    have J := congrArg (fun v:R=>z k j*v) E
    rw [←AwgnFieldProjection.finSum_scale] at J
    have H : (fun i=>z k j*(dot (Y k j) (W k i)*projectionCoefficients (W k) (hw k) (U k) i))=
        (fun i=>x k i*g k j i) := by
      funext i;dsimp only [x,g];rw [dot_comm (Y k j)];grind only
    rw [H] at J
    dsimp only [P,D]
    exact (by grind only)
  have D' : realAbs (D k j-P k j)=realAbs (P k j-D k j) := by
    rw [show D k j-P k j= -(P k j-D k j) by grind only]
    unfold realAbs
    split <;> split <;> grind only
  rw [D',F]
  exact score t j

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
