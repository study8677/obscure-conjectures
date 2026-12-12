import AWGNBalancedScaleBudget
import AWGNPairPhysicalMatrix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_scale finSum_nonneg finSum_le)

theorem site_abs_mul_nonnegative (s x : R) (hs : 0≤s) : realAbs (s*x)=s*realAbs x := by
  by_cases hx : 0≤x
  · have H := AwgnFieldToolkit.mul_nonneg hs hx
    simp only [realAbs,hx,H,ite_true]
  · have H := AwgnFieldToolkit.mul_nonneg hs (show 0≤ -x by grind)
    unfold realAbs
    simp only [hx,ite_false]
    by_cases q : 0≤s*x
    · simp only [q,ite_true]; grind
    · simp only [q,ite_false]; grind

theorem coordinate_l1_homogeneity {d : Nat} (x : Fin d→R) (s : R) (hs : 0≤s) :
    coordSize (fun j=>s*x j)=s*coordSize x := by
  unfold coordSize
  simp only [site_abs_mul_nonnegative _ _ hs,finSum_scale]

theorem realAbs_lipschitz_pair (x y : R) :
    realAbs x-realAbs y≤realAbs (x-y) ∧ realAbs y-realAbs x≤realAbs (x-y) := by
  have H := realAbs_bounds (x-y)
  unfold realAbs at *
  split <;> split <;> split <;> grind

theorem limit_real_abs_general (x : Nat→R) (a : R) (h : RealConverges x a) :
    RealConverges (fun t=>realAbs (x t)) (realAbs a) := by
  intro ε he
  obtain ⟨N,H⟩ := h ε he
  refine ⟨N,fun n hn=>?_⟩
  have P := H n hn
  have J := realAbs_lipschitz_pair (x n) a
  have Q : realAbs (x n-a)<ε := by
    unfold realAbs
    split <;> grind
  grind

theorem coord_size_general_limit {d : Nat} (x : Nat→Fin d→R) (v : Fin d→R)
    (hx : ∀ j,RealConverges (fun t=>x t j) (v j)) :
    RealConverges (fun t=>coordSize (x t)) (coordSize v) :=
  limit_finSum _ _ (fun j=>limit_real_abs_general _ _ (hx j))

theorem reciprocal_diverges_to_zero (T : Nat→R) (ht : ∀ n,0<T n) (hinf : DivergesPositively T) :
    RealConverges (fun n=>(1:R)/T n) 0 := by
  intro ε hε
  obtain ⟨N,H⟩ := hinf (1/ε)
  have E := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show ε≠0 by grind)
  refine ⟨N,fun n hn=>?_⟩
  have F := H n hn
  have D := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show T n≠0 by have t:=ht n;grind)
  have J := AwgnFieldToolkit.mul_pos hε (show 0<T n-1/ε by grind)
  have K := inverse_positive_of_positive _ (ht n)
  constructor
  · by_cases h : (1:R)/T n-0<ε
    · exact h
    · have W := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show ε≤(1:R)/T n by grind)
        (AwgnFieldToolkit.le_of_lt (ht n))
      grind
  · grind

theorem scaled_site_profile_near_zero {m d : Nat} (x y : Nat→Fin m→Fin d→R)
    (T : Nat→R) (ht : ∀ n,0<T n) (hinf : DivergesPositively T)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0) :
    ∀ i,RealConverges
      (fun t=>((1:R)/T t)*siteProfile (scaledCenter (x t) (y t) (T t)) i) 0 := by
  intro i
  let s := fun t=>(1:R)/T t
  let c := fun t=>pairCenter (x t i) (y t i)
  have E : (fun t=>s t*siteProfile (scaledCenter (x t) (y t) (T t)) i)=
      (fun t=>s t+coordSize (c t)) := by
    funext t
    change s t*(1+coordSize (fun j=>T t*c t j))=_
    rw [coordinate_l1_homogeneity (c t) (T t) (AwgnFieldToolkit.le_of_lt (ht t))]
    have F : s t*T t=1 := AwgnFieldToolkit.div_mul_cancel (by have H:=ht t;grind)
    grind
  rw [E]
  have J := limit_add _ _ _ _ (reciprocal_diverges_to_zero T ht hinf)
    (coord_size_limit_zero c (hraw i))
  have z : (0:R)+0=0 := by grind
  rwa [z] at J

theorem weighted_site_profile_limit {m d : Nat} (X : Nat→Fin m→Fin d→R)
    (w : Nat→R) (ω : R) (v : Fin d→R) (i : Fin m)
    (hw0 : ∀ t,0≤w t) (hw : RealConverges w ω)
    (hv : ∀ j,RealConverges (fun t=>w t*X t i j) (v j)) :
    RealConverges (fun t=>w t*siteProfile (X t) i) (ω+coordSize v) := by
  have E : (fun t=>w t*siteProfile (X t) i)=(fun t=>w t+coordSize (fun j=>w t*X t i j)) := by
    funext t
    rw [coordinate_l1_homogeneity _ _ (hw0 t)]
    unfold siteProfile
    grind
  rw [E]
  exact limit_add _ _ _ _ hw (coord_size_general_limit (fun t j=>w t*X t i j) v hv)

theorem site_l1_positive_of_nonzero {d : Nat} (x : Fin d→R) (hx : ∃ i,x i≠0) :
    0<coordSize x := by
  obtain ⟨i,ne⟩ := hx
  have L := finite_sum_entry_le (fun j=>realAbs (x j)) (fun j=>(realAbs_bounds _).1) i
  have C := realAbs_pos (x i) ne
  change realAbs (x i)≤coordSize x at L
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
