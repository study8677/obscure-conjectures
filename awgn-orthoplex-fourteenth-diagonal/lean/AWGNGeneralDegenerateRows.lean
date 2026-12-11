import AWGNDegenerateThreePhysicalRows

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_succ finSum_zero_size CoordinateIndependent)

def general_degenerateFirst {f : Nat} (i : Fin 2) : Fin (3+f) := triA (b:=1) (f:=f) i
def general_degenerateThird {f : Nat} : Fin (3+f) := triB (a:=2) (f:=f) (0:Fin 1)
def general_degenerateFinite {f : Nat} (r : Fin f) : Fin (3+f) := triF (a:=2) (b:=1) r

theorem general_physical_pair_singleton_target_row {d f : Nat}
    (x y : Fin (3+f)→Fin d→R) (T K s L : R)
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
    let A := coordinates (fun i=>X (general_degenerateFirst i)) α
    let B := general_degenerateThird (f:=f)
    let P := 2*C*finSum (fun i=>α i*N (general_degenerateFirst i))
    let SF := finSum (fun r : Fin f=>N (general_degenerateFinite r)*N (general_degenerateFinite r))
    let U := dot A (X B)
    let g := projectionCoefficients V hi A
    (∀ i,N (general_degenerateFirst i)≤L*α i)→
    (C*s*s)*finSum (fun i=>N i*N i)≤1/2→
    (∀ j,realAbs (g j)≤P*s*N j) ∧
    realAbs (g B)≤2*((s+P*s*s*s*L)*(K-U)+(C*P*s*s*s*SF)*N B) := by
  intro X V N C A B P SF U g bal small
  obtain ⟨h,H,J⟩ := physical_weighted_target_rows (a:=2) (b:=1) (f:=f) x y T K s L (N B)
    ht hk hs hL hu cap α (fun _=>1) hα bal
    (fun j=>by
      have E : j=0 := by omega
      subst j
      change N B≤N B*1
      grind) small
  have Q : ∀ j,realAbs (g j)≤P*s*N j := H
  refine ⟨Q,?_⟩
  have E := weighted_centroid_deficit_identity (fun i=>X (general_degenerateFirst i)) (fun _ : Fin 1=>X B)
    α (fun _=>1) K mass (by rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero])
  have JJ : N B*realAbs (g B)≤
    2*((s+P*s*s*s*L)*N B*(K-U)+(C*P*s*s*s*SF)*(N B*N B)) := by
    have O (f : Fin 1→R) : finSum f=f 0 := by
      rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
    unfold weightedMagnitude at J
    simp only [O] at J
    have E' : finSum (fun i=>α i*(K-dot (X (general_degenerateFirst i)) (X B)))=K-U := by
      rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero] at E
      change 1*finSum (fun i=>α i*(K-dot (X (general_degenerateFirst i)) (X B)))=
        K-dot A (coordinates (fun _ : Fin 1=>X B) (fun _=>1)) at E
      rw [coordinates_single_scalar] at E
      have F : (fun j=>1*X B j)=(X B) := by funext j;grind
      rw [F,Lean.Grind.Semiring.one_mul] at E
      exact E
    change N B*realAbs (g B)≤
      2*((s+P*s*s*s*L)*N B*(1*finSum (fun i=>α i*(K-dot (X (general_degenerateFirst i)) (X B))))+
        (C*P*s*s*s*SF)*(N B*N B)) at J
    rwa [E',Lean.Grind.Semiring.one_mul] at J
  have Hn := site_profile_ge_one X B
  by_cases E : realAbs (g B)≤2*((s+P*s*s*s*L)*(K-U)+(C*P*s*s*s*SF)*N B)
  · exact E
  · have H := AwgnFieldToolkit.mul_pos (show 0<N B by grind)
      (show 0<realAbs (g B)-2*((s+P*s*s*s*L)*(K-U)+(C*P*s*s*s*SF)*N B) by grind)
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
