import AWGNLimitAlgebra

namespace AwgnCompletion

open AwgnFieldProjection (matVec finSum finSum_le finSum_zero_size finSum_succ
  finSum_add finSum_single finite_min)

local notation "R" => RatCompletion

noncomputable def realAbs (x : R) : R := by
  classical
  exact if 0≤x then x else -x

theorem realAbs_bounds (x : R) :
    0≤realAbs x ∧ -(realAbs x)≤x ∧ x≤realAbs x := by
  unfold realAbs
  split <;> grind

theorem realAbs_pos (x : R) (h : x≠0) : 0<realAbs x := by
  unfold realAbs
  split <;> grind

theorem finSum_constant {n : Nat} (c : R) :
    finSum (n:=n) (fun _=>c)=(n:R)*c := by
  induction n with
  | zero => simp only [finSum_zero_size]; grind
  | succ n ih =>
    simp only [finSum_succ]
    change c+finSum (n:=n) (fun _=>c)=((n+1 : Nat):R)*c
    rw [ih]
    have H : ((n+1 : Nat):R)=(n:R)+1 := Lean.Grind.Semiring.ofNat_succ n
    rw [H]
    grind

def eye (n : Nat) (i j : Fin n) : R := if i=j then 1 else 0

theorem matVec_eye {n : Nat} (v : Fin n→R) : matVec (eye n) v=v := by
  funext i
  unfold matVec
  have E : (fun j : Fin n => eye n i j*v j) = fun j => if j=i then v j else 0 := by
    funext j
    by_cases h : i=j
    · subst j
      simp [eye,Lean.Grind.Semiring.one_mul]
    · have hh : j≠i := Ne.symm h
      simp [eye,h,hh,Lean.Grind.Semiring.zero_mul]
  rw [E,finSum_single]

theorem matVec_matrix_add {n : Nat} (A B : Fin n→Fin n→R) (v : Fin n→R) :
    matVec (fun i j=>A i j+B i j) v =
      fun i=>matVec A v i+matVec B v i := by
  funext i
  unfold matVec
  rw [←finSum_add]
  congr
  funext j
  grind

theorem near_identity_no_kernel {n : Nat} (A : Fin n→Fin n→R) (δ : R)
    (hc : (n:R)*δ<1)
    (hA : ∀ i j, -δ≤A i j-eye n i j ∧ A i j-eye n i j≤δ)
    (v : Fin n→R) (hv : ∀ i, matVec A v i=0) : ∀ i, v i=0 := by
  classical
  intro i
  by_cases hzero : v i=0
  · exact hzero
  exfalso
  let B : Fin n→Fin n→R := fun a b=>A a b-eye n a b
  obtain ⟨k,hk⟩ := finite_min (fun j=> -realAbs (v j)) i
  let M := realAbs (v k)
  have HM : ∀ j, realAbs (v j)≤M := by
    intro j
    have H := hk j
    dsimp [M]
    grind
  have HMpos : 0<M := by
    have hh := realAbs_pos (v i) hzero
    have H := HM i
    grind
  have bound k j : -(δ*M)≤ B k j*v j ∧ B k j*v j≤δ*M := by
    have hb := hA k j
    have hr := realAbs_bounds (v j)
    have hm := HM j
    have hx : -M≤v j ∧ v j≤M := by grind
    exact real_mul_cap (B k j) (v j) δ M hb hx
  have upper : matVec B v k ≤ (n:R)*(δ*M) := by
    have H := finSum_le (fun j=>B k j*v j) (fun _=>δ*M) (fun j=>(bound k j).2)
    rw [finSum_constant] at H
    exact H
  have lower : (n:R)*(-(δ*M)) ≤ matVec B v k := by
    have H := finSum_le (fun _=> -(δ*M)) (fun j=>B k j*v j) (fun j=>(bound k j).1)
    rw [finSum_constant] at H
    exact H
  have eq : matVec A v k=v k+matVec B v k := by
    have H : A=(fun i j=>eye n i j+B i j) := by
      funext i j
      unfold B
      grind
    have E := congrFun (matVec_matrix_add (eye n) B v) k
    rw [←H,matVec_eye] at E
    exact E
  have hvk := hv k
  by_cases hsign : 0≤v k
  · have hM : M=v k := by simp [M,realAbs,hsign]
    have H := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hc HMpos
    grind
  · have hM : M= -v k := by simp [M,realAbs,hsign]
    have H := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hc HMpos
    grind

theorem near_identity_solution_bound {n : Nat} (A : Fin n→Fin n→R) (δ C : R)
    (hc : (n:R)*δ ≤ 1/2)
    (hA : ∀ i j, -δ≤A i j-eye n i j ∧ A i j-eye n i j≤δ)
    (v : Fin n→R)
    (hv : ∀ i, -C≤matVec A v i ∧ matVec A v i≤C) :
    ∀ i, -(2*C)≤v i ∧ v i≤2*C := by
  classical
  intro i
  let B : Fin n→Fin n→R := fun a b => A a b-eye n a b
  obtain ⟨k,hk⟩ := finite_min (fun j=> -realAbs (v j)) i
  let M := realAbs (v k)
  have HM : ∀ j, realAbs (v j)≤M := by
    intro j
    have H := hk j
    dsimp [M]
    grind
  have HMpos : 0≤M := (realAbs_bounds (v k)).1
  have bound k j : -(δ*M)≤ B k j*v j ∧ B k j*v j≤δ*M := by
    have hb := hA k j
    have hr := realAbs_bounds (v j)
    have hm := HM j
    have hx : -M≤v j ∧ v j≤M := by grind
    exact real_mul_cap (B k j) (v j) δ M hb hx
  have upper : matVec B v k ≤ (n:R)*(δ*M) := by
    have H := finSum_le (fun j=>B k j*v j) (fun _=>δ*M) (fun j=>(bound k j).2)
    rw [finSum_constant] at H
    exact H
  have lower : (n:R)*(-(δ*M)) ≤ matVec B v k := by
    have H := finSum_le (fun _=> -(δ*M)) (fun j=>B k j*v j) (fun j=>(bound k j).1)
    rw [finSum_constant] at H
    exact H
  have eq : matVec A v k=v k+matVec B v k := by
    have H : A=(fun i j=>eye n i j+B i j) := by
      funext i j
      unfold B
      grind
    have E := congrFun (matVec_matrix_add (eye n) B v) k
    rw [←H,matVec_eye] at E
    exact E
  have hvc := hv k
  have factor := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hc HMpos
  have hM : M≤2*C := by
    by_cases hsign : 0≤v k
    · have hM : M=v k := by simp [M,realAbs,hsign]
      grind
    · have hM : M= -v k := by simp [M,realAbs,hsign]
      grind
  have H0 := HM i
  have H1 := realAbs_bounds (v i)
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
