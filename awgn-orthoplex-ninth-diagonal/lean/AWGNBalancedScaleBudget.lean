import AWGNPhysicalThreeSpanningRays

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_le finSum_nonneg finSum_scale)

noncomputable def balancedMajorizer {m : Nat} (N : Fin m→R) (h : R) : R :=
  finSum (fun i=>N i*N i)/h

theorem balanced_majorizer_controls {m : Nat} (N α : Fin m→R) (h : R)
    (h0 : 0<h) (hN : ∀ i,0≤N i) (hα : ∀ i,0≤α i) (hbal : ∀ i,h≤α i*N i) :
    ∀ i,N i≤balancedMajorizer N h*α i := by
  intro i
  let S := finSum (fun j=>N j*N j)
  have H := finite_sum_entry_le (fun j=>N j*N j)
    (fun j=>AwgnFieldToolkit.mul_nonneg (hN j) (hN j)) i
  have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (hα i)
  have Nn := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (hbal i) (hN i)
  have D : balancedMajorizer N h*h=S := AwgnFieldToolkit.div_mul_cancel (by grind)
  by_cases e : N i≤balancedMajorizer N h*α i
  · exact e
  · have A := AwgnFieldToolkit.mul_pos h0 (show 0<N i-balancedMajorizer N h*α i by grind)
    change N i*N i≤S at H
    change α i*(N i*N i)≤α i*S at M
    rw [←D] at M
    have J : α i*(balancedMajorizer N h*h)=h*(balancedMajorizer N h*α i) := by grind
    rw [J] at M
    grind

theorem reciprocal_balance_quadratic_budget {m : Nat} (N α : Fin m→R) (h C B s : R)
    (h0 : 0<h) (hC : 0≤C) (hs : 0≤s) (hN : ∀ i,0≤N i)
    (hupper : ∀ i,α i*N i≤B*h) :
    (2*C*finSum (fun i=>α i*N i))*s*s*balancedMajorizer N h ≤
      2*C*((m:R)*B)*finSum (fun i=>(s*N i)*(s*N i)) := by
  let S := finSum (fun i=>N i*N i)
  let U := finSum (fun i=>α i*N i)
  let L := balancedMajorizer N h
  have D : L*h=S := AwgnFieldToolkit.div_mul_cancel (by grind)
  have hl : 0≤L := by
    have Q := finSum_nonneg (fun i=>N i*N i) (fun i=>AwgnFieldToolkit.mul_nonneg (hN i) (hN i))
    exact le_div_of_mul_le 0 _ _ h0 (by change h*0≤_; grind)
  have A : U≤(m:R)*(B*h) := by
    have H := finSum_le _ _ hupper
    rw [finSum_const_real] at H
    change U≤_ at H
    grind
  have Bmul := AwgnFieldToolkit.mul_le_mul_of_nonneg_right A hl
  have K : U*L≤((m:R)*B)*S := by grind
  have non := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
    (show 0≤(2:R) by grind) hC) hs) hs
  have U1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left K non
  have F : finSum (fun i=>(s*N i)*(s*N i))=(s*s)*S := by
    have E : (fun i=>(s*N i)*(s*N i))=(fun i=>(s*s)*(N i*N i)) := by
      funext i
      grind
    rw [E,finSum_scale]
  rw [F]
  change (2*C*U)*s*s*L≤_
  grind

theorem nonnegative_squeeze_zero (a b : Nat→R) (hb : RealConverges b 0)
    (ha : ∀ n,0≤a n) (hab : ∀ n,a n≤b n) : RealConverges a 0 := by
  intro ε hε
  obtain ⟨N,H⟩ := hb ε hε
  refine ⟨N,fun t ht=>?_⟩
  have P := H t ht
  have Q := ha t
  have Rr := hab t
  constructor <;> grind

theorem reciprocal_balance_coefficient_tends_zero {m : Nat} (N α : Nat→Fin m→R)
    (h s : Nat→R) (C B : R) (h0 : ∀ t,0<h t) (hC : 0≤C) (hs : ∀ t,0≤s t)
    (hN : ∀ t i,0≤N t i) (hα : ∀ t i,0≤α t i)
    (hsmall : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (hupper : ∀ t i,α t i*N t i≤B*h t) :
    RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N t i))*s t*s t*
      balancedMajorizer (N t) (h t)) 0 := by
  let Q := fun t=>finSum (fun i=>(s t*N t i)*(s t*N t i))
  have lQ : RealConverges Q 0 := by
    have P := limit_finSum (fun t i=>(s t*N t i)*(s t*N t i)) (fun _=>(0:R)*0)
      (fun i=>limit_mul _ _ _ _ (hsmall i) (hsmall i))
    simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] using P
  have L := limit_mul _ _ _ _ (limit_const (2*C*((m:R)*B))) lQ
  rw [AwgnFieldToolkit.mul_zero] at L
  refine nonnegative_squeeze_zero _ _ L ?_ ?_
  · intro t
    have u0 : 0≤finSum (fun i=>α t i*N t i) := finSum_nonneg _
      (fun i=>AwgnFieldToolkit.mul_nonneg (hα t i) (hN t i))
    have L0 : 0≤balancedMajorizer (N t) (h t) := by
      have Q0 := finSum_nonneg (fun i=>N t i*N t i) (fun i=>AwgnFieldToolkit.mul_nonneg (hN t i) (hN t i))
      exact le_div_of_mul_le 0 _ _ (h0 t) (by change h t*0≤_; grind)
    exact AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
        (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (by grind : (0:R)≤2) hC) u0)
        (hs t)) (hs t)) L0
  · intro t
    exact reciprocal_balance_quadratic_budget (N t) (α t) (h t) C B (s t)
      (h0 t) hC (hs t) (hN t) (hupper t)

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
