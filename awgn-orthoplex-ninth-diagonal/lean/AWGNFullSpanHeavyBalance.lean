import AWGNSpanningConvexWeights
import AWGNGeneralPhysicalOppositeTransfer
import AWGNMovingSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent codeGram basisVec)
open AwgnFieldToolkit (mul_nonneg mul_pos le_trans)

/-- A full-dimensional limiting positive dependence is stable for nearby
weighted profiles. Recompute barycentric weights on every tail point. -/
theorem stable_positive_barycentric_weights {d : Nat}
    (X : Nat→Fin (d+1)→Fin d→R) (v : Fin (d+1)→Fin d→R)
    (hv : ∀ i j,RealConverges (fun t=>X t i j) (v i j))
    (l : Fin (d+1)→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lc : coordinates v l=fun _=>0)
    (hi : CoordinateIndependent (fun i=>Fin.cases (1:R) (v i))) :
    ∃ N : Nat,∃ lam : Nat→Fin (d+1)→R,
      (∀ i,RealConverges (fun t=>lam t i) (l i)) ∧
      (∀ t i,0<lam t i) ∧ (∀ t,finSum (lam t)=1) ∧
      (∀ t,coordinates (X (t+N)) (lam t)=fun _=>0) := by
  let A : Nat→Fin (d+1)→Fin (d+1)→R := fun t i j=>Fin.cases (1:R) (X t i) j
  let A₀ : Fin (d+1)→Fin (d+1)→R := fun i j=>Fin.cases (1:R) (v i) j
  have hA i j : RealConverges (fun t=>A t i j) (A₀ i j) := by
    refine Fin.cases ?_ (fun j=>hv i j) j
    exact limit_const _
  let e : Fin (d+1)→R := basisVec 0
  have el : coordinates A₀ l=e := by
    funext j
    refine Fin.cases ?_ (fun j=>?_) j
    · change finSum (fun i=>l i*1)=e 0
      simpa [e,basisVec,Lean.Grind.Semiring.mul_one] using lm
    · change coordinates v l j=e j.succ
      rw [lc]
      simp [e,basisVec,Fin.succ_ne_zero]
  let μ := movingCoefficients A (fun _=>e)
  have μL i : RealConverges (fun t=>μ t i) (l i) := by
    have H := moving_coefficients_limit A A₀ (fun _=>e) e hi hA (fun _=>limit_const _) i
    rwa [coefficients_eq_of_representation A₀ hi e l el] at H
  have gL i j : RealConverges (fun t=>codeGram (A t) i j) (codeGram A₀ i j) :=
    limit_dot _ _ _ _ (hA i) (hA j)
  have gram := independent_gram_trivial A₀ hi
  obtain ⟨J,hJ⟩ := limit_invertibility_stable (fun t=>codeGram (A t)) (codeGram A₀)
    (matrixInverse (codeGram A₀) gram) gL (matrix_inverse_left _ gram)
  have ind t (ht : J≤t) : CoordinateIndependent (A t) := by
    intro c hc i
    apply hJ t ht c
    exact (AwgnFieldProjection.codeGram_kernel_iff (A t) c).mpr hc
  obtain ⟨U,hU⟩ := eventual_representation_of_moving_span A A₀ hi hA
  have one i : ∃ M,∀ t,M≤t→0<μ t i := by
    obtain ⟨M,hM⟩ := μL i (l i/2) (by have p:=lp i;grind)
    refine ⟨M,fun t ht=>?_⟩
    have P := (hM t ht).2
    have p := lp i
    grind
  obtain ⟨S,hS⟩ := general_finite_common_tail (fun t i=>0<μ t i) one
  let N := J+U+S
  have rep t : coordinates (A (t+N)) (μ (t+N))=e :=
    hU (t+N) (by dsimp [N];omega) _ (AwgnFieldProjection.basis_spans _ (ind (t+N) (by dsimp [N];omega)) e)
  refine ⟨N,(fun t=>μ (t+N)),(fun i=>convergence_after_common_tail _ _ (μL i) N),
    (fun t=>hS (t+N) (by dsimp [N];omega)),?_,?_⟩
  · intro t
    have H := congrFun (rep t) 0
    change finSum (fun i=>μ (t+N) i*1)=e 0 at H
    simpa [e,basisVec,Lean.Grind.Semiring.mul_one] using H
  · intro t
    funext j
    have H := congrFun (rep t) j.succ
    change coordinates (X (t+N)) (μ (t+N)) j=e j.succ at H
    simpa [e,basisVec,Fin.succ_ne_zero] using H

/-- Converting stable positive weights on normalized rays into weights
on their raw projected counterparts preserves balance and its scale. -/
theorem full_span_balance_from_stable_weights {d : Nat}
    (X : Nat→Fin (d+1)→Fin d→R) (w N lam : Nat→Fin (d+1)→R) (s : Nat→R) (C : R)
    (w0 : ∀ t i,0<w t i) (l0 : ∀ t i,0<lam t i)
    (n0 : ∀ t i,0≤N t i) (s0 : ∀ t,0≤s t) (C0 : 0≤C)
    (l : Fin (d+1)→R) (lp : ∀ i,0<l i) (lL : ∀ i,RealConverges (fun t=>lam t i) (l i))
    (nv : Fin (d+1)→R) (np : ∀ i,0<nv i) (nL : ∀ i,RealConverges (fun t=>w t i*N t i) (nv i))
    (ns : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (zero : ∀ t,coordinates (fun i j=>w t i*X t i j) (lam t)=fun _=>0) :
    ∃ J : Nat,∃ α : Nat→Fin (d+1)→R,∃ LA : Nat→R,
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,N (t+J) i≤LA t*α t i) ∧
      (∀ t,coordinates (X (t+J)) (α t)=fun _=>0) ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (t+J) i))*s (t+J)*s (t+J)*LA t) 0 := by
  let raw := fun t i=>lam t i*w t i
  obtain ⟨ell,up,ell0,up0,J,Jbounds⟩ := positive_sequence_family_boxes
    (fun t i=>raw t i*N t i) (fun i=>l i*nv i)
    (fun i=>by
      have E := limit_mul _ _ _ _ (lL i) (nL i)
      have eq : (fun t=>raw t i*N t i)=(fun t=>lam t i*(w t i*N t i)) := by funext t;dsimp [raw];grind only
      rwa [eq])
    (fun i=>mul_pos (lp i) (np i))
  let α := fun t=>normalizedWeights (raw (t+J))
  let z := fun t=>ell/finSum (raw (t+J))
  let LA := fun t=>balancedMajorizer (N (t+J)) (z t)
  have raw0 t i : 0<raw (t+J) i := mul_pos (l0 _ i) (w0 _ i)
  have mass0 t : 0<finSum (raw (t+J)) := positive_weight_mass _ (by omega) (raw0 t)
  have a0 t i : 0≤α t i := by
    have Rr := mul_pos (raw0 t i) (inverse_positive_of_positive _ (mass0 t))
    change 0≤raw (t+J) i/finSum (raw (t+J))
    grind
  have a1 t : finSum (α t)=1 := normalized_weights_mass_one _ (mass0 t)
  have bounds t : 0<z t ∧ ∀ i,z t≤α t i*N (t+J) i ∧ α t i*N (t+J) i≤(up/ell)*z t :=
    normalized_weights_ratio_bounds (raw (t+J)) (N (t+J)) ell up (mass0 t) ell0 (fun i=>Jbounds _ (by omega) i)
  have L0 t : 0≤LA t := le_div_of_mul_le 0 _ _ (bounds t).1 (by
    have H := AwgnFieldProjection.finSum_nonneg (fun i=>N (t+J) i*N (t+J) i) (fun i=>mul_nonneg (n0 _ i) (n0 _ i))
    grind)
  have B t i : N (t+J) i≤LA t*α t i :=
    balanced_majorizer_controls _ _ _ (bounds t).1 (n0 _) (a0 t) (fun i=>(bounds t).2 i |>.1) i
  have budget := reciprocal_balance_coefficient_tends_zero
    (fun t=>N (t+J)) α z (fun t=>s (t+J)) C (up/ell) (fun t=>(bounds t).1) C0
    (fun t=>s0 _) (fun t=>n0 _) a0 (fun i=>convergence_after_common_tail _ _ (ns i) J)
    (fun t i=>(bounds t).2 i |>.2)
  refine ⟨J,α,LA,a0,a1,L0,B,?_,budget⟩
  intro t
  apply coordinates_normalized_weights_zero (X (t+J)) (raw (t+J)) (mass0 t)
  intro j
  have Z := congrFun (zero (t+J)) j
  unfold coordinates at Z ⊢
  have E : (fun i=>raw (t+J) i*X (t+J) i j)=(fun i=>lam (t+J) i*(w (t+J) i*X (t+J) i j)) := by
    funext i;dsimp [raw];grind only
  rwa [E]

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
