import AWGNDegenerateThreeSingletonRow
import AWGNPhysicalWeightedTargetRows
import AWGNRescaledProjectionLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_succ finSum_zero_size CoordinateIndependent)

def degenerateFirst (i : Fin 2) : Fin 5 := triA (b:=1) (f:=2) i
def degenerateThird : Fin 5 := triB (a:=2) (f:=2) (0:Fin 1)
def degenerateFinite (r : Fin 2) : Fin 5 := triF (a:=2) (b:=1) r

theorem physical_pair_singleton_target_row {d : Nat}
    (x y : Fin 5→Fin d→R) (T K s L : R)
    (ht : 0<T) (hk : 0≤K) (hs : s=1/T) (hL : 0≤L)
    (hu : ∀ i,dot (x i) (x i)=1 ∧ dot (y i) (y i)=1)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K)
    (α : Fin 2→R) (hα : ∀ i,0≤α i) (mass : finSum α=1)
    (hi : CoordinateIndependent (physicalAxis x y)) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    let N := siteProfile X
    let C := K+1
    let A := coordinates (fun i=>X (degenerateFirst i)) α
    let B := degenerateThird
    let P := 2*C*finSum (fun i=>α i*N (degenerateFirst i))
    let SF := finSum (fun r : Fin 2=>N (degenerateFinite r)*N (degenerateFinite r))
    let U := dot A (X B)
    let g := projectionCoefficients V hi A
    (∀ i,N (degenerateFirst i)≤L*α i)→
    (C*s*s)*finSum (fun i=>N i*N i)≤1/2→
    (∀ j,realAbs (g j)≤P*s*N j) ∧
    realAbs (g B)≤2*((s+P*s*s*s*L)*(K-U)+(C*P*s*s*s*SF)*N B) := by
  intro X V N C A B P SF U g bal small
  obtain ⟨h,H,J⟩ := physical_weighted_target_rows (a:=2) (b:=1) (f:=2) x y T K s L (N B)
    ht hk hs hL hu cap α (fun _=>1) hα bal
    (fun j=>by
      have E : j=0 := by omega
      subst j
      change N B≤N B*1
      grind) small
  have Q : ∀ j,realAbs (g j)≤P*s*N j := H
  refine ⟨Q,?_⟩
  have E := weighted_centroid_deficit_identity (fun i=>X (degenerateFirst i)) (fun _ : Fin 1=>X B)
    α (fun _=>1) K mass (by rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero])
  have JJ : N B*realAbs (g B)≤
    2*((s+P*s*s*s*L)*N B*(K-U)+(C*P*s*s*s*SF)*(N B*N B)) := by
    have O (f : Fin 1→R) : finSum f=f 0 := by
      rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
    unfold weightedMagnitude at J
    simp only [O] at J
    have E' : finSum (fun i=>α i*(K-dot (X (degenerateFirst i)) (X B)))=K-U := by
      rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero] at E
      change 1*finSum (fun i=>α i*(K-dot (X (degenerateFirst i)) (X B)))=
        K-dot A (coordinates (fun _ : Fin 1=>X B) (fun _=>1)) at E
      rw [coordinates_single_scalar] at E
      have F : (fun j=>1*X B j)=(X B) := by funext j;grind
      rw [F,Lean.Grind.Semiring.one_mul] at E
      exact E
    change N B*realAbs (g B)≤
      2*((s+P*s*s*s*L)*N B*(1*finSum (fun i=>α i*(K-dot (X (degenerateFirst i)) (X B))))+
        (C*P*s*s*s*SF)*(N B*N B)) at J
    rwa [E',Lean.Grind.Semiring.one_mul] at J
  have Hn := site_profile_ge_one X B
  by_cases E : realAbs (g B)≤2*((s+P*s*s*s*L)*(K-U)+(C*P*s*s*s*SF)*N B)
  · exact E
  · have H := AwgnFieldToolkit.mul_pos (show 0<N B by grind)
      (show 0<realAbs (g B)-2*((s+P*s*s*s*L)*(K-U)+(C*P*s*s*s*SF)*N B) by grind)
    grind

theorem physical_singleton_projection_all_rows {m d : Nat}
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
    (∀ j,realAbs (projectionCoefficients V ind (X i) j)≤(2*C)*s*N i*N j) ∧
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
  refine ⟨fun j=>?_,physical_singleton_projection_diagonal x y T K s ht hk hs hu cap ind i small⟩
  have J := hgi j
  have E : 2*(C*s*N i)*N j=2*C*s*N i*N j := by grind
  rwa [E] at J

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
