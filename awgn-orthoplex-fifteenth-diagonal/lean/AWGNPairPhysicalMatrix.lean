import AWGNAntipodalPairAlgebra
import AWGNMultiscaleRowBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates codeGram codeGram_kernel_iff coordinates CoordinateIndependent
  finSum finSum_sub finSum_single matVec)

noncomputable def physicalAxis {m d : Nat} (x y : Fin m→Fin d→R) (i : Fin m) : Fin d→R :=
  pairAxis (x i) (y i)

noncomputable def scaledCenter {m d : Nat} (x y : Fin m→Fin d→R) (T : R) (i : Fin m) : Fin d→R :=
  fun j=>T*pairCenter (x i) (y i) j

noncomputable def siteProfile {m d : Nat} (X : Fin m→Fin d→R) (i : Fin m) : R :=
  1+coordSize (X i)

noncomputable def axisDefect {m d : Nat} (V : Fin m→Fin d→R) (i j : Fin m) : R :=
  (if i=j then 1 else 0)-dot (V i) (V j)

theorem scale_center_dot {m d : Nat} (x y : Fin m→Fin d→R) (T : R) (i j : Fin m) :
    dot (scaledCenter x y T i) (scaledCenter x y T j) =
      (T*T)*dot (pairCenter (x i) (y i)) (pairCenter (x j) (y j)) := by
  unfold scaledCenter
  rw [dot_scale_left_real,dot_scale_right_real]
  grind

theorem scale_center_axis_dot {m d : Nat} (x y : Fin m→Fin d→R) (T : R) (i j : Fin m) :
    dot (scaledCenter x y T i) (physicalAxis x y j) =
      T*dot (pairCenter (x i) (y i)) (physicalAxis x y j) := by
  unfold scaledCenter
  rw [dot_scale_left_real]

theorem center_axis_pythagoras {d : Nat} (x y : Fin d→R)
    (hx : dot x x=1) (hy : dot y y=1) :
    dot (pairCenter x y) (pairCenter x y)+dot (pairAxis x y) (pairAxis x y)=1 := by
  obtain ⟨A,_,_,B⟩ := scaled_paired_cross_terms x y x y (1:R)
  grind

theorem physical_pair_sharp_box {m d : Nat} (x y : Fin m→Fin d→R) (T K : R) {i j : Fin m}
    (hxu : (T*T)*dot (x i) (x j)≤K) (hxv : (T*T)*dot (x i) (y j)≤K)
    (hyu : (T*T)*dot (y i) (x j)≤K) (hyv : (T*T)*dot (y i) (y j)≤K) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    let D := K-dot (X i) (X j)
    0≤D ∧
      realAbs (T*dot (X i) (V j))≤D ∧
      realAbs (T*dot (X j) (V i))≤D ∧
      realAbs ((T*T)*dot (V i) (V j))≤D := by
  intro X V D
  have H := sharp_center_axis_and_axis_axis_cap (x i) (y i) (x j) (y j) (T*T) K hxu hxv hyu hyv
  obtain ⟨Z,A,B,E⟩ := H
  have C := scale_center_dot x y T i j
  have I := scale_center_axis_dot x y T i j
  have J := scale_center_axis_dot x y T j i
  change dot (X i) (X j)=_ at C
  change dot (X i) (V j)=_ at I
  change dot (X j) (V i)=_ at J
  have bE : dot (pairAxis (x i) (y i)) (pairCenter (x j) (y j)) =
      dot (pairCenter (x j) (y j)) (V i) := dot_comm _ _
  rw [bE] at B
  have Def : D=K-(T*T)*dot (pairCenter (x i) (y i)) (pairCenter (x j) (y j)) := by
    dsimp only [D]
    rw [C]
  have EI : T*dot (X i) (V j)=(T*T)*dot (pairCenter (x i) (y i)) (pairAxis (x j) (y j)) := by
    rw [I]
    change T*(T*dot (pairCenter (x i) (y i)) (pairAxis (x j) (y j)))=_
    grind
  have EJ : T*dot (X j) (V i)=(T*T)*dot (pairCenter (x j) (y j)) (V i) := by
    rw [J]
    change T*(T*dot (pairCenter (x j) (y j)) (V i))=_
    grind
  rw [Def,EI,EJ]
  exact ⟨Z,multiscale_abs_of_box _ _ A,multiscale_abs_of_box _ _ B,multiscale_abs_of_box _ _ E⟩

theorem site_profile_ge_one {m d : Nat} (X : Fin m→Fin d→R) (i : Fin m) :
    1≤siteProfile X i := by
  have P := coord_size_nonnegative (X i)
  unfold siteProfile
  grind

theorem site_profile_dot {m d : Nat} (X : Fin m→Fin d→R) (i j : Fin m) :
    realAbs (dot (X i) (X j))≤siteProfile X i*siteProfile X j := by
  have A := coord_size_nonnegative (X i)
  have B := coord_size_nonnegative (X j)
  have C := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show coordSize (X i)≤siteProfile X i by
    unfold siteProfile;grind) B
  have D := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show coordSize (X j)≤siteProfile X j by
    unfold siteProfile;grind) (show 0≤siteProfile X i by unfold siteProfile;grind)
  exact AwgnFieldToolkit.le_trans (multiscale_abs_of_box _ _ (coord_dot_size_bound _ _))
    (AwgnFieldToolkit.le_trans C D)

theorem abs_bound_from_positive_scale (a t B : R) (ht : 0<t)
    (h : realAbs (t*a)≤B) : realAbs a≤B/t := by
  have A := realAbs_bounds (t*a)
  have P : t*a≤B := by grind
  have Q : t*(-a)≤B := by grind
  have L := le_div_of_mul_le a B t ht P
  have U := le_div_of_mul_le (-a) B t ht Q
  exact multiscale_abs_of_box a (B/t) ⟨by grind,L⟩

theorem physical_pair_matrix_profiles {m d : Nat} (x y : Fin m→Fin d→R) (T K : R)
    (ht : 0<T) (hk : 0≤K) (hu : ∀ i,dot (x i) (x i)=1 ∧ dot (y i) (y i)=1)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    let N := siteProfile X
    (∀ i j,realAbs (axisDefect V i j)≤((K+1)/(T*T))*N i*N j) ∧
    (∀ i j,realAbs (dot (X i) (V j))≤((K+1)/T)*N i*N j) := by
  intro X V N
  have n1 i : 1≤N i := site_profile_ge_one X i
  have n0 i : 0≤N i := by have H:=n1 i;grind
  have TT : 0<T*T := AwgnFieldToolkit.mul_pos ht ht
  have D i j : K-dot (X i) (X j)≤(K+1)*N i*N j := by
    have A := site_profile_dot X i j
    have B := (realAbs_bounds (dot (X i) (X j))).2.1
    have C := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (n1 i) (n0 j)
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
      (show 1≤N i*N j by have J := n1 j;grind) hk
    grind
  have Bdiv (U B : R) (hU : 0<U) (b₁ b₂ : R) :
      (B*b₁*b₂)/U=(B/U)*b₁*b₂ := by
    have H := AwgnFieldToolkit.div_mul_cancel (a:=B*b₁*b₂) (show U≠0 by grind)
    have J := AwgnFieldToolkit.div_mul_cancel (a:=B) (show U≠0 by grind)
    have EQ : ((B*b₁*b₂)/U-(B/U)*b₁*b₂)*U=0 := by grind
    grind
  constructor
  · intro i j
    by_cases E : i=j
    · subst j
      have H := center_axis_pythagoras (x i) (y i) (hu i).1 (hu i).2
      have W : axisDefect V i i=dot (pairCenter (x i) (y i)) (pairCenter (x i) (y i)) := by
        have G : dot (V i) (V i)=dot (pairAxis (x i) (y i)) (pairAxis (x i) (y i)) := rfl
        simp only [axisDefect,ite_true]
        grind
      have L : realAbs ((T*T)*axisDefect V i i)≤N i*N i := by
        rw [W,←scale_center_dot]
        exact site_profile_dot X i i
      have A := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
        (show 1≤K+1 by grind) (AwgnFieldToolkit.mul_nonneg (n0 i) (n0 i))
      have L' : realAbs ((T*T)*axisDefect V i i)≤(K+1)*N i*N i := by grind
      simpa only [Bdiv (T*T) (K+1) TT] using abs_bound_from_positive_scale _ _ _ TT L'
    · obtain ⟨A,B,C,Dd⟩ := cap i j E
      obtain ⟨_,_,_,H⟩ := physical_pair_sharp_box x y T K A B C Dd
      change realAbs ((T*T)*dot (V i) (V j))≤K-dot (X i) (X j) at H
      have O : axisDefect V i j= -dot (V i) (V j) := by simp [axisDefect,E]; grind
      have Q : (T*T)*axisDefect V i j= -((T*T)*dot (V i) (V j)) := by rw [O];grind
      have B0 := realAbs_bounds ((T*T)*dot (V i) (V j))
      have J := multiscale_abs_of_box ((T*T)*axisDefect V i j) (K-dot (X i) (X j))
        ⟨by grind,by grind⟩
      exact (Bdiv (T*T) (K+1) TT (N i) (N j)) ▸ abs_bound_from_positive_scale _ _ _ TT
        (AwgnFieldToolkit.le_trans J (D i j))
  · intro i j
    by_cases E : i=j
    · subst j
      have H := paired_center_self_axis (x i) (y i) (by have G:=hu i; grind)
      have A := scale_center_axis_dot x y T i i
      change dot (X i) (V i)=T*dot (pairCenter (x i) (y i)) (pairAxis (x i) (y i)) at A
      rw [H,AwgnFieldToolkit.mul_zero] at A
      rw [A]
      have J : 0≤(K+1)/T := le_div_of_mul_le 0 _ _ ht (by grind)
      have P := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg J (n0 i)) (n0 i)
      unfold realAbs
      split <;> grind
    · obtain ⟨A,B,C,Dd⟩ := cap i j E
      obtain ⟨_,H,_,_⟩ := physical_pair_sharp_box x y T K A B C Dd
      change realAbs (T*dot (X i) (V j))≤K-dot (X i) (X j) at H
      exact (Bdiv T (K+1) ht (N i) (N j)) ▸ abs_bound_from_positive_scale _ _ _ ht
        (AwgnFieldToolkit.le_trans H (D i j))

theorem projection_as_gram_solve {m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) (x : Fin d→R) :
    ∀ i,projectionCoefficients V h x i=dot (x) (V i)+
      finSum (fun j=>axisDefect V i j*projectionCoefficients V h x j) := by
  intro i
  let g := projectionCoefficients V h x
  have G := congrFun (linearSolve_spec (codeGram V) (independent_gram_trivial V h)
      (fun j=>dot (V j) x)) i
  change finSum (fun j=>dot (V i) (V j)*g j)=dot (V i) x at G
  have E : (fun j=>axisDefect V i j*g j)=(fun j=>
      (if j=i then g i else 0)-dot (V i) (V j)*g j) := by
    funext j
    by_cases eq : j=i
    · subst j; simp [axisDefect] <;> grind
    · simp [axisDefect,eq,Ne.symm eq] <;> grind
  change g i=dot x (V i)+finSum (fun j=>axisDefect V i j*g j)
  rw [E,finSum_sub,finSum_single,G,dot_comm x]
  grind

theorem projection_as_pair_score_correction {m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) (x y : Fin d→R) :
    dot x y-dot (orthogonalResidual V h x) (orthogonalResidual V h y)=
      finSum (fun j=>projectionCoefficients V h x j*dot y (V j)) := by
  have E := orthogonal_residual_pair V h y x
  rw [dot_comm y x,dot_comm (orthogonalResidual V h y),dot_coordinates] at E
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
