import AWGNDegeneratePhysicalNegativeBudget
import AWGNGeneralDegenerateCommonBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_succ finSum_zero_size
  finSum_nonneg finSum_scale CoordinateIndependent)

theorem general_physical_negative_mixed_finite_receiver_budget {d f : Nat}
    (x y : Fin (3+f)→Fin d→R) (T K s LA : R)
    (ht : 0<T) (hk : 0≤K) (hs : s=1/T) (hLA : 0≤LA)
    (hu : ∀ i,dot (x i) (x i)=1 ∧ dot (y i) (y i)=1)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K)
    (α : Fin 2→R) (hα : ∀ i,0≤α i) (ma : finSum α=1)
    (hi : CoordinateIndependent (physicalAxis x y))
    (θ γ c L : R) (hθ : 0≤θ) (hγ : 0≤γ) (mθ : θ+γ=1) (hc : 0≤c) (hL : K+1≤L)
    (r : Fin f) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    let N := siteProfile X
    let C := K+1
    let Z := C*s*s*finSum (fun j=>N j*N j)
    let A := coordinates (fun i=>X (general_degenerateFirst i)) α
    let B := X general_degenerateThird
    let Rv := X (general_degenerateFinite r)
    let n := N general_degenerateThird
    let P := 2*C*finSum (fun i=>α i*N (general_degenerateFirst i))
    let SF := finSum (fun r : Fin f=>N (general_degenerateFinite r)*N (general_degenerateFinite r))
    let U := dot (vectorMix A B θ γ) Rv
    let τ := 2*(s+P*s*s*s*LA)
    let H := 2*(n*n)
    let J := 2*(C*P*s*s*s*SF)*n
    let D := K-dot B Rv
    (∀ i,N (general_degenerateFirst i)≤LA*α i)→Z≤1/2→
    γ*(2*C*n)≤c*θ*P→θ*(K-dot A B)≤L+γ*H→
    U≤K ∧ realAbs (U-dot (orthogonalResidual V hi (vectorMix A B θ γ))
      (orthogonalResidual V hi Rv))≤
      (((1+c)*P*s*s*LA)+(τ*H+L*H*s)*s)*(K-U)+
      (τ*L+θ*J)*s*D+((1+c)*θ*P)*(C*N (general_degenerateFinite r))*s*s*SF := by
  intro X V N C Z A B Rv n P SF U τ H J D bal small cscale defAB
  let g := projectionCoefficients V hi A
  let h := projectionCoefficients V hi B
  let u := fun j=>dot Rv (V j)
  let da := fun i=>K-dot (X (general_degenerateFirst i)) Rv
  have ja (i : Fin 2) : general_degenerateFinite r≠general_degenerateFirst i := by
    intro E
    have F := congrArg Fin.val E
    change 3+r.val=i.val at F
    omega
  have jb : general_degenerateFinite r≠general_degenerateThird := by
    intro E
    have F := congrArg Fin.val E
    change 3+r.val=2 at F
    omega
  have sp : 0≤s := by rw [hs];exact AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ ht)
  have C0 : 0≤C := by dsimp [C];grind
  have n0 j : 0≤N j := by have E:=site_profile_ge_one X j;grind
  have P0 : 0≤P := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (by grind) C0)
    (finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα i) (n0 _)))
  have τ0 : 0≤τ := by
    have Q := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg P0 sp) sp) sp) hLA
    dsimp [τ]
    grind
  have H0 : 0≤H := by
    have G := AwgnFieldToolkit.mul_nonneg (n0 general_degenerateThird) (n0 general_degenerateThird)
    dsimp [H,n]
    grind
  have getcap i j (ne : i≠j) : 0≤K-dot (X i) (X j) := by
    obtain ⟨a,b,c,d⟩ := cap i j ne
    exact (physical_pair_sharp_box x y T K a b c d).1
  have da0 i : 0≤da i := getcap _ _ (Ne.symm (ja i))
  have Db0 : 0≤D := getcap _ _ (Ne.symm jb)
  have EqA : finSum (fun i=>α i*da i)=K-dot A Rv := by
    have E : (fun i=>α i*da i)=(fun i=>K*α i-α i*dot Rv (X (general_degenerateFirst i))) := by
      funext i
      dsimp [da]
      rw [AwgnFieldProjection.dot_comm Rv]
      grind
    rw [E,AwgnFieldProjection.finSum_sub,finSum_scale,ma]
    change _=K-dot (coordinates (fun i=>X (general_degenerateFirst i)) α) Rv
    rw [AwgnFieldProjection.dot_comm _ Rv,AwgnFieldProjection.dot_coordinates]
    grind
  have Eq : K-U=θ*finSum (fun i=>α i*da i)+γ*D := by
    rw [EqA]
    change K-dot (vectorMix A B θ γ) Rv=θ*(K-dot A Rv)+γ*(K-dot B Rv)
    rw [vector_mix_dot_left]
    grind
  have A0 := AwgnFieldToolkit.mul_nonneg hθ (finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα i) (da0 i)))
  have B0 := AwgnFieldToolkit.mul_nonneg hγ Db0
  have Ea : θ*finSum (fun i=>α i*da i)≤K-U := by rw [Eq];grind
  have Eb : γ*D≤K-U := by rw [Eq];grind
  have Ucap : U≤K := by grind
  refine ⟨Ucap,?_⟩
  have GA := general_physical_pair_singleton_target_row x y T K s LA ht hk hs hLA hu cap α hα ma hi bal small
  have GB := physical_singleton_projection_all_rows x y T K s ht hk hs hu cap hi general_degenerateThird small
  have gB : realAbs (g general_degenerateThird)≤τ*(K-dot A B)+J := by
    have L := GA.2
    change realAbs (g general_degenerateThird)≤_ at L
    dsimp [τ,J]
    grind
  have hB : realAbs (h general_degenerateThird)≤L*H*s := by
    have G := GB.2
    have hC : C≤L := hL
    have Q := AwgnFieldToolkit.mul_nonneg (show 0≤L-C*Z by
      have M := AwgnFieldToolkit.mul_nonneg C0 (show 0≤1-Z by grind)
      grind) (AwgnFieldToolkit.mul_nonneg H0 sp)
    change realAbs (h general_degenerateThird)≤2*C*s*(n*n)*Z at G
    dsimp [H] at Q ⊢
    grind
  have su j (ne : general_degenerateFinite r≠j) :
      realAbs (u j)≤s*(K-dot (X j) Rv) := by
    obtain ⟨a,b,c,d⟩ := cap (general_degenerateFinite r) j ne
    have H := (physical_pair_sharp_box x y T K a b c d).2.1
    change realAbs (T*u j)≤K-dot Rv (X j) at H
    rw [AwgnFieldProjection.dot_comm Rv] at H
    have G := abs_bound_from_positive_scale _ _ _ ht H
    change realAbs (u j)≤(K-dot (X j) Rv)/T at G
    have Eq : (K-dot (X j) Rv)/T=s*(K-dot (X j) Rv) := by rw [hs];grind
    rwa [Eq] at G
  have suF j : realAbs (u j)≤(C*N (general_degenerateFinite r))*s*N j := by
    have P := (physical_pair_matrix_profiles x y T K ht hk hu cap).2 (general_degenerateFinite r) j
    change realAbs (u j)≤((K+1)/T)*N (general_degenerateFinite r)*N j at P
    have Eq : ((K+1)/T)*N (general_degenerateFinite r)*N j=(C*N (general_degenerateFinite r))*s*N j := by
      rw [hs]
      dsimp [C]
      grind
    rwa [Eq] at P
  have G := degenerate_negative_receiver_from_row_bounds
    (fun i=>N (general_degenerateFirst i)) (fun j=>N (general_degenerateFinite j)) α da
    (fun i=>g (general_degenerateFirst i)) (fun i=>h (general_degenerateFirst i)) (fun i=>u (general_degenerateFirst i))
    (fun j=>g (general_degenerateFinite j)) (fun j=>h (general_degenerateFinite j)) (fun j=>u (general_degenerateFinite j))
    (g general_degenerateThird) (h general_degenerateThird) (u general_degenerateThird) θ γ P (2*C*n) c s LA
    (C*N (general_degenerateFinite r)) τ (K-dot A B) L H J D (K-U) hθ hγ sp P0 hc hLA τ0 H0
    (by have H : C≤L:=hL;grind)
    (fun _=>n0 _) (fun _=>n0 _) da0 cscale bal (fun i=>GA.1 (general_degenerateFirst i)) (fun i=>by
      have L:=GB.1 (general_degenerateFirst i)
      have E : 2*C*s*n*N (general_degenerateFirst i)=2*C*n*s*N (general_degenerateFirst i) := by grind
      rwa [E] at L)
    (fun i=>su _ (ja i)) (fun j=>GA.1 (general_degenerateFinite j)) (fun j=>by
      have L:=GB.1 (general_degenerateFinite j)
      have E : 2*C*s*n*N (general_degenerateFinite j)=2*C*n*s*N (general_degenerateFinite j) := by grind
      rwa [E] at L) (fun _=>suF _) defAB gB hB (su _ jb) Ea Eb
  change realAbs (dot (vectorMix A B θ γ) Rv-dot (orthogonalResidual V hi (vectorMix A B θ γ))
    (orthogonalResidual V hi Rv))≤_
  rw [projection_as_pair_score_correction,projection_coefficients_vector_mix,finSum_three_blocks (a:=2) (b:=1) (f:=f)]
  have zz (l : Fin 1→R) : finSum l=l 0 := by rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
  rw [zz]
  exact G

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
