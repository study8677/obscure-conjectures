import AWGNFullSpanHeavyBalance
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent codeGram basisVec)
open AwgnFieldToolkit (mul_nonneg mul_pos le_trans)

/-- Converting stable positive weights on normalized rays into weights
on their raw projected counterparts preserves balance and its scale. -/
theorem full_span_balance_from_stable_weights_density {d : Nat}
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
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (t+J) i))*s (t+J)*s (t+J)*LA t) 0 ∧
      let den := fun t=>finSum (fun i=>lam (t+J) i*w (t+J) i)
      (∀ t,0<den t) ∧ (∀ t i,α t i=lam (t+J) i*w (t+J) i/den t) := by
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
  refine ⟨J,α,LA,a0,a1,L0,B,?_,budget,mass0,fun _ _=>rfl⟩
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
