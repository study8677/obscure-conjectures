import AWGNWeightedAssembledFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (IndexedRank OriginData orthogBlocks dot dot_comm CoordinateIndependent coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

noncomputable def centroidRawProfile {d : Nat} (x : Fin d→R) : R := 1+coordSize x

theorem centroid_raw_profile_nonneg {d : Nat} (x : Fin d→R) : 0≤centroidRawProfile x := by
  have H := coord_size_nonnegative x
  unfold centroidRawProfile
  grind only

theorem centroid_unscaled_limit_zero {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (B : CentroidBlock m) (bm : B∈centroidBlocks C) :
    ∀ j,RealConverges (fun t=>B.center X t j) 0 := by
  obtain ⟨_,bs,bdep,bu⟩ := centroid_block_limit_data C B bm
  have hx := fun i=>hX (B.ix i)
  have hw := moving_affine_weights_limit (B.points X) (fun i=>V (B.ix i)) B.q hx bs bdep bu
  exact moving_affine_centroid_limit (B.points X) (fun i=>V (B.ix i)) B.q hx bdep hw

theorem normalized_row_owner_profile_vanishes {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (B : CentroidBlock m) (bm : B∈centroidBlocks C) :
    RealConverges (fun t=>((1:R)/T t)*centroidRawProfile (fun j=>T t*B.center X t j)) 0 := by
  have H := limit_add _ _ _ _ (inverse_diverging_scale_vanishes T ht hT)
    (coord_size_limit_zero _ (centroid_unscaled_limit_zero C X hX B bm))
  rw [AwgnFieldToolkit.zero_add] at H
  have Eq : (fun t=>1/T t+coordSize (B.center X t))=
      (fun t=>((1:R)/T t)*centroidRawProfile (fun j=>T t*B.center X t j)) := by
    funext t
    unfold centroidRawProfile
    rw [coordinate_l1_homogeneity _ _ (le_of_lt (ht t))]
    have J : ((1:R)/T t)*T t=1 := AwgnFieldToolkit.div_mul_cancel (by have H := ht t;grind only)
    grind only
  rwa [Eq] at H

/-- The near-identity estimate is small even when a centroid's scaled norm
is unbounded, because all unscaled affine centers converge to zero. -/
theorem frame_row_scaled_profile_square_vanishes {n : Nat}
    (N : Nat→Fin n→R) (T : Nat→R) (G : R)
    (ht : ∀ t,0<T t)
    (H : ∀ i,RealConverges (fun t=>((1:R)/T t)*N t i) 0) :
    RealConverges (fun t=>(G/(T t*T t))*finSum (fun i=>N t i*N t i)) 0 := by
  have P := limit_finSum (fun t i=>(((1:R)/T t)*N t i)*((1/T t)*N t i)) (fun _=>(0:R)*0)
    (fun i=>limit_mul _ _ _ _ (H i) (H i))
  simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero] at P
  have Q := limit_mul _ _ _ _ (limit_const G) P
  rw [AwgnFieldToolkit.mul_zero] at Q
  have Eq : (fun t=>G*finSum (fun i=>(((1:R)/T t)*N t i)*((1/T t)*N t i)))=
      (fun t=>(G/(T t*T t))*finSum (fun i=>N t i*N t i)) := by
    funext t
    have F : (fun i=>(((1:R)/T t)*N t i)*((1/T t)*N t i)) =
        (fun i=>(((1:R)/T t)*(1/T t))*(N t i*N t i)) := by funext i;grind only
    rw [F,AwgnFieldProjection.finSum_scale]
    have p : T t*T t≠0 := by have H := AwgnFieldToolkit.mul_pos (ht t) (ht t);grind only
    have E : G/(T t*T t)*(T t*T t)=G := AwgnFieldToolkit.div_mul_cancel p
    have S : ((1:R)/T t)*T t=1 :=
      AwgnFieldToolkit.div_mul_cancel (by have H := ht t;grind only)
    have Z : (G/(T t*T t)-G*((1/T t)*(1/T t)))*(T t*T t)=0 := by grind only
    have eq : G/(T t*T t)=G*((1/T t)*(1/T t)) := by
      have ne : 0<T t*T t := AwgnFieldToolkit.mul_pos (ht t) (ht t)
      by_cases A : G/(T t*T t)-G*((1/T t)*(1/T t))=0
      · grind only
      · have K := AwgnFieldToolkit.div_mul_cancel (a:=G/(T t*T t)-G*((1/T t)*(1/T t))) p
        have M := congrArg (fun u : R=> u*(1/(T t*T t))) Z
        grind only
    rw [eq]
    grind only
  rwa [Eq] at Q

theorem assembled_coarse_frame_profile {m d n : Nat}
    (b : Fin n→CentroidBlock m) (e : Fin n→Fin d→R) (z : CentroidBlock m→Fin d→R)
    (K a g : R) (hk : 0≤K) (ha : 0≤a) (hg : 0≤g)
    (Bsel : CentroidBlock m→Prop)
    (diag : ∀ i,dot (e i) (e i)=1)
    (same : ∀ i j,b i=b j→i≠j→dot (e i) (e j)=0)
    (cross : ∀ i j,b i≠b j→realAbs (dot (e i) (e j))≤g*(K-dot (z (b i)) (z (b j))))
    (norm : ∀ i B,Bsel B→b i=B→dot (e i) (z B)=0)
    (mix : ∀ i B,Bsel B→b i≠B→realAbs (dot (e i) (z B))≤a*(K-dot (z (b i)) (z B))) :
    let N := fun i=>centroidRawProfile (z (b i))
    (∀ i j,realAbs (axisDefect e i j)≤(g*(K+1))*N i*N j) ∧
    (∀ i B,Bsel B→realAbs (dot (z B) (e i))≤(a*(K+1))*centroidRawProfile (z B)*N i) := by
  intro N
  have gp : 0≤g*(K+1) := mul_nonneg hg (by grind only)
  have ap : 0≤a*(K+1) := mul_nonneg ha (by grind only)
  have nn i : 0≤N i := centroid_raw_profile_nonneg _
  have az : realAbs (0:R)=0 := by unfold realAbs; simp
  constructor
  · intro i j
    have rhs' : 0≤(g*(K+1))*N i*N j := mul_nonneg (mul_nonneg gp (nn i)) (nn j)
    by_cases ij : i=j
    · subst j
      have h : axisDefect e i i=0 := by unfold axisDefect; rw [ite_eq_left rfl,diag]; grind only
      rwa [h,az]
    · by_cases bi : b i=b j
      · have h : axisDefect e i j=0 := by unfold axisDefect; rw [ite_eq_right ij,same i j bi ij]; grind only
        rwa [h,az]
      · let D := K-dot (z (b i)) (z (b j))
        have H := centroid_deficit_profile_bound (z (b i)) (z (b j)) K hk
        have Q := AwgnFieldToolkit.le_trans (cross i j bi) (mul_le_mul_of_nonneg_left H hg)
        have E : axisDefect e i j= -dot (e i) (e j) := by unfold axisDefect; rw [ite_eq_right ij]; grind only
        rw [E]
        apply multiscale_abs_of_box
        have W := realAbs_bounds (dot (e i) (e j))
        dsimp [N,centroidRawProfile]
        constructor <;> grind only
  · intro i B bm
    rw [dot_comm]
    by_cases bi : b i=B
    · rw [norm i B bm bi,az]
      exact mul_nonneg (mul_nonneg ap (centroid_raw_profile_nonneg _)) (nn i)
    · have H := centroid_deficit_profile_bound (z (b i)) (z B) K hk
      have Q := AwgnFieldToolkit.le_trans (mix i B bm bi) (mul_le_mul_of_nonneg_left H ha)
      dsimp [N,centroidRawProfile]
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
