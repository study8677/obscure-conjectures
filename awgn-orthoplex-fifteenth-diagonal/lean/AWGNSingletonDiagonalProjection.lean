import AWGNDegenerateThreeMixAlgebra
import AWGNPairWeightedProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum finSum_scale CoordinateIndependent)

theorem vanishing_rhs_sharp_gram_diagonal {m : Nat}
    (N g rhs : Fin m→R) (H : Fin m→Fin m→R) (c b : R)

    (hH : ∀ i j,realAbs (H i j)≤c*N i*N j)
    (hg : ∀ j,realAbs (g j)≤b*N j)
    (sys : ∀ i,g i=rhs i+finSum (fun j=>H i j*g j))
    (i : Fin m) (hzero : rhs i=0) :
    realAbs (g i)≤b*(c*finSum (fun j=>N j*N j))*N i := by
  have P j : realAbs (H i j*g j)≤(b*c*N i)*(N j*N j) := by
    have F := abs_product_of_caps _ _ _ _ (hH i j) (hg j)
    have Q : (c*N i*N j)*(b*N j)=(b*c*N i)*(N j*N j) := by grind
    rwa [Q] at F
  have J := abs_sum_of_caps (fun j=>H i j*g j) (fun j=>(b*c*N i)*(N j*N j)) P
  rw [finSum_scale] at J
  have F := sys i
  rw [hzero,AwgnFieldToolkit.zero_add] at F
  rw [F]
  have E : (b*c*N i)*finSum (fun j=>N j*N j)=b*(c*finSum (fun j=>N j*N j))*N i := by grind
  rwa [E] at J

theorem physical_singleton_projection_diagonal {m d : Nat}
    (x y : Fin m→Fin d→R) (T K s : R) (ht : 0<T) (hk : 0≤K) (hs : s=1/T)
    (hu : ∀ i,dot (x i) (x i)=1 ∧ dot (y i) (y i)=1)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K)
    (ind : CoordinateIndependent (physicalAxis x y)) (i : Fin m) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    let N := siteProfile X
    let C := K+1
    let δ := C*s*s*finSum (fun j=>N j*N j)
    δ≤1/2→
    realAbs (projectionCoefficients V ind (X i) i)≤(2*C)*s*(N i*N i)*δ := by
  intro X V N C δ small
  have sp : 0≤s := by rw [hs];exact AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ ht)
  have C0 : 0≤C := by dsimp [C];grind
  have n0 j : 0≤N j := by have E:=site_profile_ge_one X j;grind
  obtain ⟨aH,av⟩ := physical_pair_matrix_profiles x y T K ht hk hu cap
  have H j k : realAbs (axisDefect V j k)≤(C*s*s)*N j*N k := by
    have E := aH j k
    change realAbs (axisDefect V j k)≤((K+1)/(T*T))*N j*N k at E
    have D : (K+1)/(T*T)=C*s*s := by rw [hs]; dsimp [C];grind
    rwa [D] at E
  have B j : realAbs (dot (X i) (V j))≤(C*s*N i)*N j := by
    have E := av i j
    change realAbs (dot (X i) (V j))≤((K+1)/T)*N i*N j at E
    have D : (K+1)/T=C*s := by rw [hs];dsimp [C];grind
    rwa [D] at E
  have B0 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg C0 sp) (n0 i)
  have H0 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg C0 sp) sp
  let g := projectionCoefficients V ind (X i)
  have sys := projection_as_gram_solve V ind (X i)
  have hgi := multiscale_solve_preserves_profile _ g (fun j=>dot (X i) (V j)) (axisDefect V)
    (C*s*s) (C*s*N i) H0 B0 n0 small H B sys
  have ez : dot (X i) (V i)=0 := by
    have E := scale_center_axis_dot x y T i i
    change dot (X i) (V i)=T*dot (pairCenter (x i) (y i)) (pairAxis (x i) (y i)) at E
    rw [paired_center_self_axis (x i) (y i) (by have G:=hu i;grind),AwgnFieldToolkit.mul_zero] at E
    exact E
  have G := vanishing_rhs_sharp_gram_diagonal N g (fun j=>dot (X i) (V j)) (axisDefect V)
    (C*s*s) (2*(C*s*N i)) H hgi sys i ez
  change realAbs (g i)≤2*(C*s*N i)*δ*N i at G
  have Eq : 2*(C*s*N i)*δ*N i=2*C*s*(N i*N i)*δ := by grind
  rwa [Eq] at G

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
