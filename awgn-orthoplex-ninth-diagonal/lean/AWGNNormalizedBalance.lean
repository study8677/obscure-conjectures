import AWGNWeightedSiteProfileLimits
import AWGNNormalPlaneGraph

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_coordinates finSum finSum_scale finSum_le finSum_nonneg)

noncomputable def normalizedWeights {m : Nat} (q : Fin m→R) : Fin m→R :=
  fun i=>q i/finSum q

theorem positive_weight_mass {m : Nat} (q : Fin m→R) (hm : 0<m) (h : ∀ i,0<q i) :
    0<finSum q := by
  let i : Fin m := ⟨0,hm⟩
  have H := finite_sum_entry_le q (fun j=>AwgnFieldToolkit.le_of_lt (h j)) i
  have Q := h i
  grind

theorem normalized_weights_mass_one {m : Nat} (q : Fin m→R) (h : 0<finSum q) :
    finSum (normalizedWeights q)=1 := by
  let M := finSum q
  have E : normalizedWeights q=(fun i=>((1:R)/M)*q i) := by
    funext i
    let n := q i
    have hM : M≠0 := by grind
    have A := AwgnFieldToolkit.div_mul_cancel (a:=n) hM
    have B := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) hM
    change n/M=(1/M)*n
    have G : (n/M-(1/M)*n)*M=0 := by grind
    grind
  rw [E,finSum_scale]
  exact AwgnFieldToolkit.div_mul_cancel (by grind)

theorem normalized_weights_ratio_bounds {m : Nat} (q N : Fin m→R) (L U : R)
    (h : 0<finSum q) (hL : 0<L)
    (hP : ∀ i,L≤q i*N i ∧ q i*N i≤U) :
    let b := L/finSum q
    0<b ∧ (∀ i,b≤normalizedWeights q i*N i ∧ normalizedWeights q i*N i≤(U/L)*b) := by
  intro b
  let M := finSum q
  have M0 : 0<M := h
  have b0 : 0<b := by
    have H := AwgnFieldToolkit.mul_pos hL (inverse_positive_of_positive _ M0)
    dsimp [b,M]
    grind
  have bM : b*M=L := AwgnFieldToolkit.div_mul_cancel (by grind)
  have UM : (U/L)*L=U := AwgnFieldToolkit.div_mul_cancel (by grind)
  refine ⟨b0,fun i=>?_⟩
  let z := normalizedWeights q i*N i
  have Z : z*M=q i*N i := by
    have H := AwgnFieldToolkit.div_mul_cancel (a:=q i) (show M≠0 by grind)
    dsimp only [z,normalizedWeights,M] at *
    grind
  obtain ⟨lo,hi⟩ := hP i
  change b≤z ∧ z≤(U/L)*b
  constructor
  · by_cases J : b≤z
    · exact J
    · have P := AwgnFieldToolkit.mul_pos M0 (show 0<b-z by grind)
      grind
  · by_cases J : z≤(U/L)*b
    · exact J
    · have P := AwgnFieldToolkit.mul_pos M0 (show 0<z-(U/L)*b by grind)
      have E : ((U/L)*b)*M=U := by
        have H : ((U/L)*b)*M=(U/L)*(b*M) := by grind
        rw [H,bM,UM]
      grind

theorem coordinates_normalized_weights_zero {m d : Nat} (Z : Fin m→Fin d→R)
    (q : Fin m→R) (hm : 0<finSum q) (hz : ∀ j,coordinates Z q j=0) :
    coordinates Z (normalizedWeights q)=fun _=>0 := by
  funext j
  let M := finSum q
  have E : (fun i=>normalizedWeights q i*Z i j)=(fun i=>((1:R)/M)*(q i*Z i j)) := by
    funext i
    let p := q i
    have hM : M≠0 := by grind
    have U := AwgnFieldToolkit.div_mul_cancel (a:=p) hM
    have V := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) hM
    change (p/M)*Z i j=(1/M)*(p*Z i j)
    have S : ((p/M)*Z i j-(1/M)*(p*Z i j))*M=0 := by grind
    grind
  unfold coordinates
  rw [E,finSum_scale]
  change ((1:R)/M)*coordinates Z q j=0
  rw [hz,AwgnFieldToolkit.mul_zero]

theorem finite_receiver_product_budget_limit {a f : Nat}
    (N : Nat→Fin (a+f)→R) (s : Nat→R) (α : Nat→Fin a→R) (v : Fin f→R) (C : R)
    (hs : ∀ t,0≤s t) (hN : ∀ t i,0≤N t i)
    (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (small : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (hfinite : ∀ j,RealConverges (fun t=>N t (Fin.natAdd a j)) (v j)) :
    ∀ r : Fin f,RealConverges (fun t=>
      (2*C*finSum (fun i=>α t i*N t (Fin.castAdd f i)))*(C*N t (Fin.natAdd a r))*s t*s t*
      finSum (fun j : Fin f=>N t (Fin.natAdd a j)*N t (Fin.natAdd a j))) 0 := by
  intro r
  let U := fun t=>finSum (fun i=>α t i*(s t*N t (Fin.castAdd f i)))
  let S := fun t=>finSum (fun i : Fin a=>s t*N t (Fin.castAdd f i))
  have lS : RealConverges S 0 := by
    have T := limit_finSum (fun t i=>s t*N t (Fin.castAdd f i)) (fun _=>0) (fun i=>small (Fin.castAdd f i))
    rwa [AwgnFieldProjection.finSum_zero] at T
  have u0 t : 0≤U t := finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα t i)
    (AwgnFieldToolkit.mul_nonneg (hs t) (hN t _)))
  have cap t : U t≤S t := by
    apply finSum_le
    intro i
    have H := finite_sum_entry_le (α t) (hα t) i
    rw [hm t] at H
    have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H
      (AwgnFieldToolkit.mul_nonneg (hs t) (hN t (Fin.castAdd f i)))
    grind
  have lU := nonnegative_squeeze_zero U S lS u0 cap
  have lP := limit_mul _ _ _ _ (limit_const (2*C)) lU
  have lQ := limit_mul _ _ _ _ (limit_const C) (small (Fin.natAdd a r))
  have lF := limit_finSum _ _ (fun i=>limit_mul _ _ _ _ (hfinite i) (hfinite i))
  rw [AwgnFieldToolkit.mul_zero] at lP lQ
  have Z := limit_mul _ _ _ _ (limit_mul _ _ _ _ lP lQ) lF
  simp only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_mul] at Z
  have eq :
      (fun t=>(2*C*U t)*(C*(s t*N t (Fin.natAdd a r)))*
        finSum (fun j : Fin f=>N t (Fin.natAdd a j)*N t (Fin.natAdd a j))) =
      (fun t=>(2*C*finSum (fun i=>α t i*N t (Fin.castAdd f i)))*(C*N t (Fin.natAdd a r))*s t*s t*
        finSum (fun j : Fin f=>N t (Fin.natAdd a j)*N t (Fin.natAdd a j))) := by
    funext t
    have S : U t=s t*finSum (fun i=>α t i*N t (Fin.castAdd f i)) := by
      unfold U
      rw [←finSum_scale]
      congr
      funext i
      grind
    rw [S]
    grind
  rwa [eq] at Z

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
